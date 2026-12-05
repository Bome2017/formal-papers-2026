module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.StrataAndPairs
public import Papers.arxiv_2606_26129.TripleAndCycles

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cross Ratio, Chain Calculus, Projective-Unitary Covariance, and Bisectors for `CH^2`

Formalizes Sections 11–14 of the paper:
- Section 11: Hermitian cross-ratio scale invariance, projective descent, and the four endpoint
  symmetries (denominator-cleared and quotient forms) over general fields with involution and `ℂ`.
- Section 12: Chain cross-ratio calculus, pole and representative descent, endpoint symmetries,
  and identification with the intrinsic cross ratio on the two-dimensional Hermitian plane `p⊥`.
- Section 13: Projective-unitary covariance of strata, algebraic invariants, incidence, complex
  geodesics, boundary chains, tautological boundary contact form, and ball-kernel automorphy.
- Section 14: Hermitian bisector polynomial, algebraic/hyperbolic bisectors and spinal spheres,
  projective descent and focus symmetry, kernel-equidistance form, projective-unitary covariance,
  and the explicit Siegel–Heisenberg spinal-sphere equation (including the point at infinity).
-/

namespace Papers.arxiv_2606_26129

public section

section CrossRatioSection

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem crossRatioNum_swap_cd (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioNum h a b d c = crossRatioDen h a b c d := by
  rw [crossRatioNum_def, crossRatioDen_def]
theorem crossRatioDen_swap_cd (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioDen h a b d c = crossRatioNum h a b c d := by
  rw [crossRatioDen_def, crossRatioNum_def]
theorem crossRatioNum_swap_ab (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioNum h b a c d = crossRatioDen h a b c d := by
  rw [crossRatioNum_def, crossRatioDen_def, mul_comm]
theorem crossRatioDen_swap_ab (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioDen h b a c d = crossRatioNum h a b c d := by
  rw [crossRatioDen_def, crossRatioNum_def, mul_comm]
theorem crossRatioNum_swap_both (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioNum h b a d c = crossRatioNum h a b c d := by
  rw [crossRatioNum_def, crossRatioNum_def, mul_comm]
theorem crossRatioDen_swap_both (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioDen h b a d c = crossRatioDen h a b c d := by
  rw [crossRatioDen_def, crossRatioDen_def, mul_comm]
theorem crossRatioNum_exchange {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (a b c d : V) : crossRatioNum h c d a b = star (crossRatioNum h a b c d) := by
  rw [crossRatioNum_def, crossRatioNum_def, star_mul, hh.star_apply, hh.star_apply, mul_comm]
theorem crossRatioDen_exchange {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (a b c d : V) : crossRatioDen h c d a b = star (crossRatioDen h a b c d) := by
  rw [crossRatioDen_def, crossRatioDen_def, star_mul, hh.star_apply, hh.star_apply]

/-- Swapping the second endpoint pair inverts the cross ratio. -/
theorem crossRatio_swap_cd (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatio h a b d c = (crossRatio h a b c d)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, inv_div]

/-- Swapping the first endpoint pair inverts the cross ratio. -/
theorem crossRatio_swap_ab (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatio h b a c d = (crossRatio h a b c d)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, inv_div, mul_comm (h c b), mul_comm (h d b)]

/-- Swapping both endpoint pairs preserves the cross ratio. -/
theorem crossRatio_swap_both (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatio h b a d c = crossRatio h a b c d := by
  rw [crossRatio_def, crossRatio_def, mul_comm (h d b), mul_comm (h c b)]

/-- Exchanging the two ordered pairs conjugates the Hermitian cross ratio. -/
theorem crossRatio_exchange {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (a b c d : V) :
    crossRatio h c d a b = star (crossRatio h a b c d) := by
  rw [crossRatio_def, crossRatio_def, star_div₀, star_mul, star_mul, hh.star_apply, hh.star_apply,
    hh.star_apply, hh.star_apply, mul_comm (h b d)]

/-- Scale invariance of the complex Hermitian cross ratio. -/
theorem crossRatio_smul_complex {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {la lb lc ld : ℂ} (ha : la ≠ 0) (hb : lb ≠ 0) (hc : lc ≠ 0)
    (hd : ld ≠ 0) (a b c d : W) :
    crossRatio h (la • a) (lb • b) (lc • c) (ld • d) = crossRatio h a b c d :=
  crossRatio_smul h ha hb hc hd a b c d

/-- Projective descent of the Hermitian cross ratio `X([a], [b]; [c], [d])` to `ℙ K V`. -/
noncomputable def projCrossRatio (h : V →ₗ[K] V →ₗ⋆[K] K)
    (x y z w : Projectivization K V) : K :=
  Projectivization.lift (fun a => Projectivization.lift (fun b => Projectivization.lift
    (fun c => Projectivization.lift (fun d => crossRatio h a.1 b.1 c.1 d.1)
      (fun u v t ht => by
        have ht0 : t ≠ 0 := fun h0 => u.2 (by rw [h0, zero_smul] at ht; exact ht)
        rw [ht]; simpa only [one_smul] using
          crossRatio_smul h one_ne_zero one_ne_zero one_ne_zero ht0 a.1 b.1 c.1 v.1) w)
    (fun u v t ht => by
      have ht0 : t ≠ 0 := fun h0 => u.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction w using Projectivization.ind with | h d hd =>
        simp only [Projectivization.lift_mk]; rw [ht]
        simpa only [one_smul] using
          crossRatio_smul h one_ne_zero one_ne_zero ht0 one_ne_zero a.1 b.1 v.1 d) z)
    (fun u v t ht => by
      have ht0 : t ≠ 0 := fun h0 => u.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction z using Projectivization.ind with | h c hc =>
        induction w using Projectivization.ind with | h d hd =>
          simp only [Projectivization.lift_mk]; rw [ht]
          simpa only [one_smul] using
            crossRatio_smul h one_ne_zero ht0 one_ne_zero one_ne_zero a.1 v.1 c d) y)
    (fun u v t ht => by
      have ht0 : t ≠ 0 := fun h0 => u.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction y using Projectivization.ind with | h b hb =>
        induction z using Projectivization.ind with | h c hc =>
          induction w using Projectivization.ind with | h d hd =>
            simp only [Projectivization.lift_mk]; rw [ht]
            simpa only [one_smul] using
              crossRatio_smul h ht0 one_ne_zero one_ne_zero one_ne_zero v.1 b c d) x

@[simp]
theorem projCrossRatio_mk (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    projCrossRatio h (Projectivization.mk K a ha) (Projectivization.mk K b hb)
      (Projectivization.mk K c hc) (Projectivization.mk K d hd) = crossRatio h a b c d := by
  rw [projCrossRatio, Projectivization.lift_mk, Projectivization.lift_mk,
    Projectivization.lift_mk, Projectivization.lift_mk]

theorem projCrossRatio_swap_cd (h : V →ₗ[K] V →ₗ⋆[K] K) (x y z w : Projectivization K V) :
    projCrossRatio h x y w z = (projCrossRatio h x y z w)⁻¹ := by
  induction x using Projectivization.ind with | h a ha =>
  induction y using Projectivization.ind with | h b hb =>
  induction z using Projectivization.ind with | h c hc =>
  induction w using Projectivization.ind with | h d hd =>
    rw [projCrossRatio_mk, projCrossRatio_mk, crossRatio_swap_cd]
theorem projCrossRatio_swap_ab (h : V →ₗ[K] V →ₗ⋆[K] K) (x y z w : Projectivization K V) :
    projCrossRatio h y x z w = (projCrossRatio h x y z w)⁻¹ := by
  induction x using Projectivization.ind with | h a ha =>
  induction y using Projectivization.ind with | h b hb =>
  induction z using Projectivization.ind with | h c hc =>
  induction w using Projectivization.ind with | h d hd =>
    rw [projCrossRatio_mk, projCrossRatio_mk, crossRatio_swap_ab]
theorem projCrossRatio_swap_both (h : V →ₗ[K] V →ₗ⋆[K] K) (x y z w : Projectivization K V) :
    projCrossRatio h y x w z = projCrossRatio h x y z w := by
  induction x using Projectivization.ind with | h a ha =>
  induction y using Projectivization.ind with | h b hb =>
  induction z using Projectivization.ind with | h c hc =>
  induction w using Projectivization.ind with | h d hd =>
    rw [projCrossRatio_mk, projCrossRatio_mk, crossRatio_swap_both]
theorem projCrossRatio_exchange {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (x y z w : Projectivization K V) :
    projCrossRatio h z w x y = star (projCrossRatio h x y z w) := by
  induction x using Projectivization.ind with | h a ha =>
  induction y using Projectivization.ind with | h b hb =>
  induction z using Projectivization.ind with | h c hc =>
  induction w using Projectivization.ind with | h d hd =>
    rw [projCrossRatio_mk, projCrossRatio_mk, crossRatio_exchange hh]

end CrossRatioSection

section ChainCrossRatioSection

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Restriction of a sesquilinear form `h` to a `K`-submodule `W`. -/
def restrictedForm (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V) : W →ₗ[K] W →ₗ⋆[K] K where
  toFun u :=
    { toFun := fun v => h u.1 v.1, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp

@[simp] theorem restrictedForm_apply (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V) (u v : W) :
    restrictedForm h W u v = h u.1 v.1 := by rfl
theorem IsHermitianForm.restrictedForm {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (W : Submodule K V) : IsHermitianForm (Papers.arxiv_2606_26129.restrictedForm h W) :=
  (isHermitianForm_iff _).mpr fun u v => hh.star_apply u.1 v.1
theorem crossRatio_restrictedForm (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V)
    (ξ₁ ξ₂ ξ₃ ξ₄ : W) :
    crossRatio (restrictedForm h W) ξ₁ ξ₂ ξ₃ ξ₄ = crossRatio h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1 := by
  rw [crossRatio_def, crossRatio_def]; simp only [restrictedForm_apply]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Chain cross ratio `X_{C_p}(ξ₁, ξ₂; ξ₃, ξ₄)` on vectors in the pole hyperplane `p⊥`. -/
noncomputable def chainCrossRatio (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W)
    (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) : ℂ := crossRatio h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1
theorem chainCrossRatio_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ = crossRatio h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1 := by rfl

/-- Projective chain cross ratio on four points of the boundary chain `C_p`. -/
noncomputable def projChainCrossRatio (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W)
    (x₁ x₂ x₃ x₄ : boundaryChain h p) : ℂ := projCrossRatio h x₁.1 x₂.1 x₃.1 x₄.1
theorem projChainCrossRatio_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W)
    (x₁ x₂ x₃ x₄ : boundaryChain h p) :
    projChainCrossRatio h p x₁ x₂ x₃ x₄ = projCrossRatio h x₁.1 x₂.1 x₃.1 x₄.1 := by rfl

theorem chainCrossRatio_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W) {l₁ l₂ l₃ l₄ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (h₄ : l₄ ≠ 0) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p (l₁ • ξ₁) (l₂ • ξ₂) (l₃ • ξ₃) (l₄ • ξ₄) =
      chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ := by
  rw [chainCrossRatio_def, chainCrossRatio_def]
  exact crossRatio_smul h h₁ h₂ h₃ h₄ ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1

theorem chainCrossRatio_pole_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {p : W} {lam : ℂ} (hlam : lam ≠ 0)
    (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h (lam • p)
      ⟨ξ₁.1, by rw [hermOrth_smul h hlam]; exact ξ₁.2⟩
      ⟨ξ₂.1, by rw [hermOrth_smul h hlam]; exact ξ₂.2⟩
      ⟨ξ₃.1, by rw [hermOrth_smul h hlam]; exact ξ₃.2⟩
      ⟨ξ₄.1, by rw [hermOrth_smul h hlam]; exact ξ₄.2⟩ =
      chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ := by
  rw [chainCrossRatio_def, chainCrossRatio_def]

theorem projChainCrossRatio_pole_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {p : W} {lam : ℂ}
    (hlam : lam ≠ 0) (x₁ x₂ x₃ x₄ : boundaryChain h p) :
    projChainCrossRatio h (lam • p)
      ⟨x₁.1, by rw [boundaryChain_smul h hlam]; exact x₁.2⟩
      ⟨x₂.1, by rw [boundaryChain_smul h hlam]; exact x₂.2⟩
      ⟨x₃.1, by rw [boundaryChain_smul h hlam]; exact x₃.2⟩
      ⟨x₄.1, by rw [boundaryChain_smul h hlam]; exact x₄.2⟩ =
      projChainCrossRatio h p x₁ x₂ x₃ x₄ := by
  rw [projChainCrossRatio_def, projChainCrossRatio_def]

theorem chainCrossRatio_swap_cd (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p ξ₁ ξ₂ ξ₄ ξ₃ = (chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄)⁻¹ :=
  crossRatio_swap_cd h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1
theorem chainCrossRatio_swap_ab (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p ξ₂ ξ₁ ξ₃ ξ₄ = (chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄)⁻¹ :=
  crossRatio_swap_ab h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1
theorem chainCrossRatio_swap_both (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p ξ₂ ξ₁ ξ₄ ξ₃ = chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ :=
  crossRatio_swap_both h ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1
theorem chainCrossRatio_exchange {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) (p : W)
    (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h p ξ₃ ξ₄ ξ₁ ξ₂ = star (chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄) :=
  crossRatio_exchange hh ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1

/-- Intrinsic chain-plane form: the cross ratio computed on `(p⊥, h|_{p⊥})` agrees with
`chainCrossRatio h p`. -/
theorem crossRatio_restrictedForm_eq_chainCrossRatio (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p : W)
    (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    crossRatio (restrictedForm h (hermOrth h p)) ξ₁ ξ₂ ξ₃ ξ₄ =
      chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ :=
  crossRatio_restrictedForm h (hermOrth h p) ξ₁ ξ₂ ξ₃ ξ₄

/-- In signature `(2, 1)`, the orthogonal complement `p⊥` of any nonzero vector `p` has complex
dimension two. -/
theorem finrank_hermOrth_eq_two {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) {p : W}
    (hp : p ≠ 0) : Module.finrank ℂ (hermOrth h p) = 2 := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun x => h x p, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  have hker : LinearMap.ker φ = hermOrth h p := by
    ext x; rw [LinearMap.mem_ker, mem_hermOrth_iff]; rfl
  have hne_bot : LinearMap.range φ ≠ ⊥ := fun hbot => hp (hh.nondegenerate_right fun x => by
    have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hx)
  have hrange : LinearMap.range φ = ⊤ := by
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    rw [eq_top_iff]; intro y _
    rw [show y = (y * c⁻¹) • c by simp [mul_assoc, inv_mul_cancel₀ hc_ne]]
    exact (LinearMap.range φ).smul_mem _ hc_mem
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, hker, hh.finrank_eq_three] at hrk; omega

end ChainCrossRatioSection

section ProjectiveUnitaryCovariance

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem pairNum_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z w : V) : pairNum h (g z) (g w) = pairNum h z w := by
  have hg' := (isHermitianUnitary_iff h g).mp hg; rw [pairNum_def, pairNum_def, hg', hg']
theorem pairDen_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z w : V) : pairDen h (g z) (g w) = pairDen h z w := by
  have hg' := (isHermitianUnitary_iff h g).mp hg; rw [pairDen_def, pairDen_def, hg', hg']
theorem pairInv_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z w : V) : pairInv h (g z) (g w) = pairInv h z w := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [pairInv_def, pairInv_def, hg', hg', hg', hg']
theorem quadrance_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z w : V) : quadrance h (g z) (g w) = quadrance h z w := by
  rw [quadrance_def, quadrance_def, pairInv_unitary h hg]
theorem gramDet2_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z w : V) : gramDet2 h (g z) (g w) = gramDet2 h z w := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [gramDet2_def, gramDet2_def, hg', hg', hg', hg']
theorem polarSpread_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (p q : V) : polarSpread h (g p) (g q) = polarSpread h p q := by
  rw [polarSpread_def, polarSpread_def, quadrance_unitary h hg]
theorem crossRatioNum_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (a b c d : V) :
    crossRatioNum h (g a) (g b) (g c) (g d) = crossRatioNum h a b c d := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [crossRatioNum_def, crossRatioNum_def, hg', hg']
theorem crossRatioDen_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (a b c d : V) :
    crossRatioDen h (g a) (g b) (g c) (g d) = crossRatioDen h a b c d := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [crossRatioDen_def, crossRatioDen_def, hg', hg']
theorem crossRatio_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (a b c d : V) :
    crossRatio h (g a) (g b) (g c) (g d) = crossRatio h a b c d := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [crossRatio_def, crossRatio_def, hg', hg', hg', hg']
theorem gramMatrix3_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z₁ z₂ z₃ : V) :
    gramMatrix3 h (g z₁) (g z₂) (g z₃) = gramMatrix3 h z₁ z₂ z₃ := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  ext i j; fin_cases i <;> fin_cases j <;> simp [gramMatrix3_apply, hg']
theorem gramDet3_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z₁ z₂ z₃ : V) :
    gramDet3 h (g z₁) (g z₂) (g z₃) = gramDet3 h z₁ z₂ z₃ := by
  rw [gramDet3_def, gramDet3_def, gramMatrix3_unitary h hg]

/-- Algebraic projective-unitary covariance of all primary invariants. -/
theorem algebraic_unitary_covariance (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) :
    (∀ z w, pairInv h (g z) (g w) = pairInv h z w) ∧
    (∀ z w, quadrance h (g z) (g w) = quadrance h z w) ∧
    (∀ z w, gramDet2 h (g z) (g w) = gramDet2 h z w) ∧
    (∀ p q, polarSpread h (g p) (g q) = polarSpread h p q) ∧
    (∀ z₁ z₂ z₃, tripleProduct h (g z₁) (g z₂) (g z₃) = tripleProduct h z₁ z₂ z₃) ∧
    (∀ a b c d, crossRatio h (g a) (g b) (g c) (g d) = crossRatio h a b c d) ∧
    (∀ z₁ z₂ z₃, gramDet3 h (g z₁) (g z₂) (g z₃) = gramDet3 h z₁ z₂ z₃) ∧
    (∀ z₁ z₂, pairCycle h (g z₁) (g z₂) = pairCycle h z₁ z₂) ∧
    (∀ z₁ z₂ z₃, tripleCycle h (g z₁) (g z₂) (g z₃) = tripleCycle h z₁ z₂ z₃) :=
  ⟨pairInv_unitary h hg, quadrance_unitary h hg, gramDet2_unitary h hg, polarSpread_unitary h hg,
    tripleProduct_unitary h hg, crossRatio_unitary h hg, gramDet3_unitary h hg,
    pairCycle_unitary h hg, tripleCycle_unitary h hg⟩

theorem projCrossRatio_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (x y z w : Projectivization K V) :
    projCrossRatio h (projEquiv g x) (projEquiv g y) (projEquiv g z) (projEquiv g w) =
      projCrossRatio h x y z w := by
  induction x using Projectivization.ind with | h a ha =>
  induction y using Projectivization.ind with | h b hb =>
  induction z using Projectivization.ind with | h c hc =>
  induction w using Projectivization.ind with | h d hd =>
    rw [projEquiv_mk, projEquiv_mk, projEquiv_mk, projEquiv_mk, projCrossRatio_mk,
      projCrossRatio_mk, crossRatio_unitary h hg]

theorem IsHermitianUnitary.orth_iff {h : V →ₗ[K] V →ₗ⋆[K] K} {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (x p : V) : h (g x) (g p) = 0 ↔ h x p = 0 := by
  have hg' := (isHermitianUnitary_iff h g).mp hg; rw [hg']

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem IsHermitianUnitary.mem_VNeg_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (z : W) : g z ∈ VNeg h ↔ z ∈ VNeg h := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [Papers.arxiv_2606_26129.mem_VNeg_iff, Papers.arxiv_2606_26129.mem_VNeg_iff, hg']
theorem IsHermitianUnitary.mem_VNull_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (z : W) : g z ∈ VNull h ↔ z ∈ VNull h := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [Papers.arxiv_2606_26129.mem_VNull_iff, Papers.arxiv_2606_26129.mem_VNull_iff, hg',
    g.map_ne_zero_iff]
theorem IsHermitianUnitary.mem_VPos_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (z : W) : g z ∈ VPos h ↔ z ∈ VPos h := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [Papers.arxiv_2606_26129.mem_VPos_iff, Papers.arxiv_2606_26129.mem_VPos_iff, hg']

theorem IsHermitianUnitary.projEquiv_mem_CH2_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g)
    (x : Projectivization ℂ W) : projEquiv g x ∈ CH2 h ↔ x ∈ CH2 h := by
  induction x using Projectivization.ind with | h z hz =>
    rw [projEquiv_mk, mk_mem_CH2_iff hh, mk_mem_CH2_iff hh, hg.mem_VNeg_iff]

theorem IsHermitianUnitary.projEquiv_mem_boundaryCH2_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (x : Projectivization ℂ W) :
    projEquiv g x ∈ boundaryCH2 h ↔ x ∈ boundaryCH2 h := by
  induction x using Projectivization.ind with | h z hz =>
    rw [projEquiv_mk, mk_mem_boundaryCH2_iff, mk_mem_boundaryCH2_iff, hg.mem_VNull_iff]

theorem IsHermitianUnitary.projEquiv_mem_positivePoles_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g)
    (x : Projectivization ℂ W) : projEquiv g x ∈ positivePoles h ↔ x ∈ positivePoles h := by
  induction x using Projectivization.ind with | h z hz =>
    rw [projEquiv_mk, mk_mem_positivePoles_iff hh, mk_mem_positivePoles_iff hh, hg.mem_VPos_iff]

private theorem image_equiv_eq_of_iff {α : Type*} (e : α ≃ α) {S T : Set α}
    (h : ∀ x, e x ∈ T ↔ x ∈ S) : e '' S = T := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (h x).mpr hx, fun hy =>
    ⟨e.symm y, (h (e.symm y)).mp (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩⟩

theorem IsHermitianUnitary.image_CH2 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) : projEquiv g '' CH2 h = CH2 h :=
  image_equiv_eq_of_iff (projEquiv g) (hg.projEquiv_mem_CH2_iff hh)
theorem IsHermitianUnitary.image_boundaryCH2 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) : projEquiv g '' boundaryCH2 h = boundaryCH2 h :=
  image_equiv_eq_of_iff (projEquiv g) hg.projEquiv_mem_boundaryCH2_iff
theorem IsHermitianUnitary.image_positivePoles {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) :
    projEquiv g '' positivePoles h = positivePoles h :=
  image_equiv_eq_of_iff (projEquiv g) (hg.projEquiv_mem_positivePoles_iff hh)

theorem projPairInv_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (x y : Projectivization ℂ W) :
    projPairInv h (projEquiv g x) (projEquiv g y) = projPairInv h x y := by
  induction x using Projectivization.ind with | h z hz =>
  induction y using Projectivization.ind with | h w hw =>
    rw [projEquiv_mk, projEquiv_mk, projPairInv_mk, projPairInv_mk, pairInv_unitary h hg]
theorem projQuadrance_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (x y : Projectivization ℂ W) :
    projQuadrance h (projEquiv g x) (projEquiv g y) = projQuadrance h x y := by
  induction x using Projectivization.ind with | h z hz =>
  induction y using Projectivization.ind with | h w hw =>
    rw [projEquiv_mk, projEquiv_mk, projQuadrance_mk, projQuadrance_mk, quadrance_unitary h hg]
theorem projPolarSpread_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (x y : Projectivization ℂ W) :
    projPolarSpread h (projEquiv g x) (projEquiv g y) = projPolarSpread h x y := by
  induction x using Projectivization.ind with | h p hp =>
  induction y using Projectivization.ind with | h q hq =>
    rw [projEquiv_mk, projEquiv_mk, projPolarSpread_mk, projPolarSpread_mk,
      polarSpread_unitary h hg]
theorem projPairCycle_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (x y : Projectivization ℂ W) :
    projPairCycle h (projEquiv g x) (projEquiv g y) = projPairCycle h x y := by
  induction x using Projectivization.ind with | h z hz =>
  induction y using Projectivization.ind with | h w hw =>
    rw [projEquiv_mk, projEquiv_mk, projPairCycle_mk, projPairCycle_mk, pairCycle_unitary h hg]
theorem projTripleCycle_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (x₁ x₂ x₃ : Projectivization ℂ W) :
    projTripleCycle h (projEquiv g x₁) (projEquiv g x₂) (projEquiv g x₃) =
      projTripleCycle h x₁ x₂ x₃ := by
  induction x₁ using Projectivization.ind with | h z₁ hz₁ =>
  induction x₂ using Projectivization.ind with | h z₂ hz₂ =>
  induction x₃ using Projectivization.ind with | h z₃ hz₃ =>
    rw [projEquiv_mk, projEquiv_mk, projEquiv_mk, projTripleCycle_mk, projTripleCycle_mk,
      tripleCycle_unitary h hg]

theorem IsHermitianUnitary.projEquiv_mem_complexGeodesic_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (p : W)
    (x : Projectivization ℂ W) :
    projEquiv g x ∈ complexGeodesic h (g p) ↔ x ∈ complexGeodesic h p := by
  induction x using Projectivization.ind with | h z hz =>
    rw [projEquiv_mk, mk_mem_complexGeodesic_iff hh, mk_mem_complexGeodesic_iff hh,
      mem_hermOrth_iff, mem_hermOrth_iff, hg.orth_iff, hg.mem_VNeg_iff]
theorem IsHermitianUnitary.projEquiv_mem_boundaryChain_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (p : W) (x : Projectivization ℂ W) :
    projEquiv g x ∈ boundaryChain h (g p) ↔ x ∈ boundaryChain h p := by
  induction x using Projectivization.ind with | h z hz =>
    rw [projEquiv_mk, mk_mem_boundaryChain_iff, mk_mem_boundaryChain_iff,
      mem_hermOrth_iff, mem_hermOrth_iff, hg.orth_iff, hg.mem_VNull_iff]
theorem IsHermitianUnitary.image_complexGeodesic {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (p : W) :
    projEquiv g '' complexGeodesic h p = complexGeodesic h (g p) :=
  image_equiv_eq_of_iff (projEquiv g) (hg.projEquiv_mem_complexGeodesic_iff hh p)
theorem IsHermitianUnitary.image_boundaryChain {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (p : W) :
    projEquiv g '' boundaryChain h p = boundaryChain h (g p) :=
  image_equiv_eq_of_iff (projEquiv g) (hg.projEquiv_mem_boundaryChain_iff p)

theorem chainCrossRatio_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (p : W) (ξ₁ ξ₂ ξ₃ ξ₄ : hermOrth h p) :
    chainCrossRatio h (g p)
      ⟨g ξ₁.1, (mem_hermOrth_iff h (g p) (g ξ₁.1)).mpr
        ((hg.orth_iff ξ₁.1 p).mpr ((mem_hermOrth_iff h p ξ₁.1).mp ξ₁.2))⟩
      ⟨g ξ₂.1, (mem_hermOrth_iff h (g p) (g ξ₂.1)).mpr
        ((hg.orth_iff ξ₂.1 p).mpr ((mem_hermOrth_iff h p ξ₂.1).mp ξ₂.2))⟩
      ⟨g ξ₃.1, (mem_hermOrth_iff h (g p) (g ξ₃.1)).mpr
        ((hg.orth_iff ξ₃.1 p).mpr ((mem_hermOrth_iff h p ξ₃.1).mp ξ₃.2))⟩
      ⟨g ξ₄.1, (mem_hermOrth_iff h (g p) (g ξ₄.1)).mpr
        ((hg.orth_iff ξ₄.1 p).mpr ((mem_hermOrth_iff h p ξ₄.1).mp ξ₄.2))⟩ =
      chainCrossRatio h p ξ₁ ξ₂ ξ₃ ξ₄ := by
  rw [chainCrossRatio_def, chainCrossRatio_def]
  exact crossRatio_unitary h hg ξ₁.1 ξ₂.1 ξ₃.1 ξ₄.1

/-- Tautological boundary contact form `α_ξ(v) = Im(h(v, ξ))` on the null cone. -/
def tautContactForm (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (ξ v : W) : ℝ := (h v ξ).im
theorem tautContactForm_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (ξ v : W) :
    tautContactForm h ξ v = (h v ξ).im := by rfl
theorem tautContactForm_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (ξ v : W) :
    tautContactForm h (g ξ) (g v) = tautContactForm h ξ v := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [tautContactForm_def, tautContactForm_def, hg']
theorem tautContactForm_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (c : ℂ) (ξ v : W) :
    tautContactForm h (c • ξ) (c • v) = ‖c‖ ^ 2 * tautContactForm h ξ v := by
  rw [tautContactForm_def, tautContactForm_def, form_smul_smul, ← scalarNorm_def,
    scalarNorm_complex, Complex.im_ofReal_mul]

/-- Full boundary contact covariance package. -/
theorem boundary_contact_covariance (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) :
    (∀ ξ, g ξ ∈ VNull h ↔ ξ ∈ VNull h) ∧
    (∀ ξ v, tautContactForm h (g ξ) (g v) = tautContactForm h ξ v) ∧
    (∀ ξ v, tautContactForm h (g ξ) (g v) = 0 ↔ tautContactForm h ξ v = 0) ∧
    (∀ p, projEquiv g '' boundaryChain h p = boundaryChain h (g p)) :=
  ⟨hg.mem_VNull_iff, tautContactForm_unitary h hg,
    fun ξ v => by rw [tautContactForm_unitary h hg], hg.image_boundaryChain⟩

end ProjectiveUnitaryCovariance

section BallKernelAutomorphy

variable {α : Type*}

/-- Integer-exponent ball kernel `K_n(z, w) = B(z, w) ^ (-n)`. -/
noncomputable def ballKernelZPow (B : α → α → ℂ) (n : ℤ) (z w : α) : ℂ := (B z w) ^ (-n)
theorem ballKernelZPow_def (B : α → α → ℂ) (n : ℤ) (z w : α) :
    ballKernelZPow B n z w = (B z w) ^ (-n) := by rfl

/-- Integer-exponent left-normalized overlap `Ω_n(z, w) = K_n(z, w) / K_n(z, z)`. -/
noncomputable def ballOverlapZPow (B : α → α → ℂ) (n : ℤ) (z w : α) : ℂ :=
  ballKernelZPow B n z w / ballKernelZPow B n z z
theorem ballOverlapZPow_def (B : α → α → ℂ) (n : ℤ) (z w : α) :
    ballOverlapZPow B n z w = ballKernelZPow B n z w / ballKernelZPow B n z z := by rfl

/-- Unconditional ball-kernel automorphy covariance for any integer exponent `n : ℤ`. -/
theorem ballKernelZPow_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (n : ℤ) (z w : α) :
    ballKernelZPow B n (g z) (g w) = (J z * star (J w)) ^ n * ballKernelZPow B n z w := by
  rw [ballKernelZPow_def, ballKernelZPow_def, hB z w, div_zpow, zpow_neg (J z * star (J w)),
    div_inv_eq_mul, mul_comm]

theorem ballKernelZPow_diag_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (n : ℤ) (z : α) :
    ballKernelZPow B n (g z) (g z) =
      (((‖J z‖ ^ 2 : ℝ) : ℂ) ^ n) * ballKernelZPow B n z z := by
  rw [ballKernelZPow_automorphy hB n z z, ← scalarNorm_def, scalarNorm_complex]

/-- Unconditional left-normalized overlap automorphy covariance for any integer exponent `n : ℤ`. -/
theorem ballOverlapZPow_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (n : ℤ) {z w : α}
    (hJz : J z ≠ 0) :
    ballOverlapZPow B n (g z) (g w) = (star (J w) / star (J z)) ^ n * ballOverlapZPow B n z w := by
  rw [ballOverlapZPow_def, ballOverlapZPow_def, ballKernelZPow_automorphy hB n z w,
    ballKernelZPow_automorphy hB n z z, mul_zpow, mul_zpow, div_zpow]
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ (zpow_ne_zero n hJz), div_mul_div_comm]

/-- Complex-exponent ball kernel `K_γ(z, w) = B(z, w) ^ (-γ)`. -/
noncomputable def ballKernelPow (B : α → α → ℂ) (γ : ℂ) (z w : α) : ℂ := (B z w) ^ (-γ)
theorem ballKernelPow_def (B : α → α → ℂ) (γ : ℂ) (z w : α) :
    ballKernelPow B γ z w = (B z w) ^ (-γ) := by rfl

/-- Complex-exponent left-normalized overlap `Ω_γ(z, w) = K_γ(z, w) / K_γ(z, z)`. -/
noncomputable def ballOverlapPow (B : α → α → ℂ) (γ : ℂ) (z w : α) : ℂ :=
  ballKernelPow B γ z w / ballKernelPow B γ z z
theorem ballOverlapPow_def (B : α → α → ℂ) (γ : ℂ) (z w : α) :
    ballOverlapPow B γ z w = ballKernelPow B γ z w / ballKernelPow B γ z z := by rfl

/-- Ball-kernel automorphy covariance for any exponent `γ : ℂ` on a multiplicative power branch. -/
theorem ballKernelPow_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (γ : ℂ) {z w : α}
    (hdiv : (B z w / (J z * star (J w))) ^ (-γ) =
      (B z w) ^ (-γ) / (J z * star (J w)) ^ (-γ)) :
    ballKernelPow B γ (g z) (g w) = (J z * star (J w)) ^ γ * ballKernelPow B γ z w := by
  rw [ballKernelPow_def, ballKernelPow_def, hB z w, hdiv, Complex.cpow_neg (J z * star (J w)),
    div_inv_eq_mul, mul_comm]

theorem ballKernelPow_diag_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (γ : ℂ) {z : α}
    (hdiv : (B z z / (J z * star (J z))) ^ (-γ) =
      (B z z) ^ (-γ) / (J z * star (J z)) ^ (-γ)) :
    ballKernelPow B γ (g z) (g z) =
      (((‖J z‖ ^ 2 : ℝ) : ℂ) ^ γ) * ballKernelPow B γ z z := by
  rw [ballKernelPow_automorphy hB γ hdiv, ← scalarNorm_def, scalarNorm_complex]

/-- Left-normalized overlap automorphy covariance for any exponent `γ : ℂ` on a multiplicative
power branch. -/
theorem ballOverlapPow_automorphy {B : α → α → ℂ} {g : α → α} {J : α → ℂ}
    (hB : ∀ z w, B (g z) (g w) = B z w / (J z * star (J w))) (γ : ℂ) {z w : α}
    (hJz : J z ≠ 0)
    (hdiv_zw : (B z w / (J z * star (J w))) ^ (-γ) =
      (B z w) ^ (-γ) / (J z * star (J w)) ^ (-γ))
    (hdiv_zz : (B z z / (J z * star (J z))) ^ (-γ) =
      (B z z) ^ (-γ) / (J z * star (J z)) ^ (-γ))
    (hmul_zw : (J z * star (J w)) ^ γ = J z ^ γ * (star (J w)) ^ γ)
    (hmul_zz : (J z * star (J z)) ^ γ = J z ^ γ * (star (J z)) ^ γ)
    (hdiv_J : (star (J w) / star (J z)) ^ γ = (star (J w)) ^ γ / (star (J z)) ^ γ) :
    ballOverlapPow B γ (g z) (g w) =
      (star (J w) / star (J z)) ^ γ * ballOverlapPow B γ z w := by
  rw [ballOverlapPow_def, ballOverlapPow_def, ballKernelPow_automorphy hB γ hdiv_zw,
    ballKernelPow_automorphy hB γ hdiv_zz, hmul_zw, hmul_zz, hdiv_J]
  have hJzg : J z ^ γ ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hJz]; exact Complex.exp_ne_zero _
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hJzg, div_mul_div_comm]

end BallKernelAutomorphy

section BisectorsAndSpinalSpheres

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem bisectorPoly_smul (h : V →ₗ[K] V →ₗ⋆[K] K) (lam mu nu : K) (a b x : V) :
    bisectorPoly h (lam • a) (mu • b) (nu • x) =
      scalarNorm lam * scalarNorm mu * scalarNorm nu * bisectorPoly h a b x := by
  simp only [bisectorPoly_def, form_smul_smul, scalarNorm_def]; ring
theorem bisectorPoly_swap (h : V →ₗ[K] V →ₗ⋆[K] K) (a b x : V) :
    bisectorPoly h b a x = -bisectorPoly h a b x := by
  rw [bisectorPoly_def, bisectorPoly_def]; ring

/-- Kernel-equidistance form of the bisector equation for non-null foci `a, b`. -/
theorem bisectorPoly_eq_zero_iff_kernel_eq (h : V →ₗ[K] V →ₗ⋆[K] K) {a b : V}
    (ha : h a a ≠ 0) (hb : h b b ≠ 0) (x : V) :
    bisectorPoly h a b x = 0 ↔ (h x a * h a x) / h a a = (h x b * h b x) / h b b := by
  rw [bisectorPoly_def, sub_eq_zero, div_eq_div_iff ha hb]

/-- Pair-invariant equidistance form of the bisector equation when `a, b, x` are all non-null. -/
theorem bisectorPoly_eq_zero_iff_pairInv_eq (h : V →ₗ[K] V →ₗ⋆[K] K) {a b x : V}
    (ha : h a a ≠ 0) (hb : h b b ≠ 0) (hx : h x x ≠ 0) :
    bisectorPoly h a b x = 0 ↔ pairInv h x a = pairInv h x b := by
  rw [bisectorPoly_eq_zero_iff_kernel_eq h ha hb x, pairInv_def, pairInv_def]
  have h1 : (h x a * h a x) / (h x x * h a a) = (h x x)⁻¹ * ((h x a * h a x) / h a a) := by
    field_simp [hx, ha]
  have h2 : (h x b * h b x) / (h x x * h b b) = (h x x)⁻¹ * ((h x b * h b x) / h b b) := by
    field_simp [hx, hb]
  rw [h1, h2, mul_right_inj' (inv_ne_zero hx)]

theorem bisectorPoly_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (a b x : V) :
    bisectorPoly h (g a) (g b) (g x) = bisectorPoly h a b x := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [bisectorPoly_def, bisectorPoly_def, hg', hg', hg', hg', hg', hg']

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem bisectorPoly_smul_complex (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (lam mu nu : ℂ) (a b x : W) :
    bisectorPoly h (lam • a) (mu • b) (nu • x) =
      ((‖lam * mu * nu‖ ^ 2 : ℝ) : ℂ) * bisectorPoly h a b x := by
  rw [bisectorPoly_smul, scalarNorm_complex, scalarNorm_complex, scalarNorm_complex]
  simp only [norm_mul, mul_pow, Complex.ofReal_mul]

/-- The algebraic bisector `𝔓(a, b) = {[x] ∈ ℙ(V) : B_{a,b}(x) = 0}`. -/
def algBisector (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) : Set (Projectivization ℂ W) :=
  {p | ∃ (x : W) (hx : x ≠ 0), p = Projectivization.mk ℂ x hx ∧ bisectorPoly h a b x = 0}
/-- The complex-hyperbolic bisector `Bis(a, b) = 𝔓(a, b) ∩ CH²`. -/
def hypBisector (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) : Set (Projectivization ℂ W) :=
  algBisector h a b ∩ CH2 h
/-- The spinal sphere `𝔖(a, b) = 𝔓(a, b) ∩ ∂CH²`. -/
def spinalSphere (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) : Set (Projectivization ℂ W) :=
  algBisector h a b ∩ boundaryCH2 h

theorem mk_mem_algBisector_iff (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) {x : W} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ algBisector h a b ↔ bisectorPoly h a b x = 0 := by
  refine ⟨fun ⟨y, _, heq, hB⟩ => ?_, fun hB => ⟨x, hx, rfl, hB⟩⟩
  rcases (Projectivization.mk_eq_mk_iff ℂ x y hx _).mp heq with ⟨c, hc⟩
  rw [← hc]
  have hsm := bisectorPoly_smul_complex h 1 1 (c : ℂ) a b y
  simp only [one_smul, one_mul, hB, mul_zero] at hsm; exact hsm
theorem mk_mem_hypBisector_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) (a b : W)
    {x : W} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ hypBisector h a b ↔
      bisectorPoly h a b x = 0 ∧ x ∈ VNeg h := by
  rw [hypBisector, Set.mem_inter_iff, mk_mem_algBisector_iff, mk_mem_CH2_iff hh]
theorem mk_mem_spinalSphere_iff (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) {x : W} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ spinalSphere h a b ↔
      bisectorPoly h a b x = 0 ∧ x ∈ VNull h := by
  rw [spinalSphere, Set.mem_inter_iff, mk_mem_algBisector_iff, mk_mem_boundaryCH2_iff]

theorem algBisector_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (a b : W) : algBisector h (lam • a) (mu • b) = algBisector h a b := by
  ext p; induction p using Projectivization.ind with | h x hx =>
    rw [mk_mem_algBisector_iff, mk_mem_algBisector_iff]
    have hsm := bisectorPoly_smul_complex h lam mu 1 a b x
    simp only [one_smul, mul_one] at hsm
    have hfac : ((‖lam * mu‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hlam hmu))).ne'
    rw [hsm, mul_eq_zero, or_iff_right hfac]
theorem hypBisector_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (a b : W) : hypBisector h (lam • a) (mu • b) = hypBisector h a b := by
  rw [hypBisector, hypBisector, algBisector_smul h hlam hmu]
theorem spinalSphere_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (a b : W) : spinalSphere h (lam • a) (mu • b) = spinalSphere h a b := by
  rw [spinalSphere, spinalSphere, algBisector_smul h hlam hmu]
theorem algBisector_swap (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) :
    algBisector h b a = algBisector h a b := by
  ext p; induction p using Projectivization.ind with | h x hx =>
    rw [mk_mem_algBisector_iff, mk_mem_algBisector_iff, bisectorPoly_swap, neg_eq_zero]
theorem hypBisector_swap (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) :
    hypBisector h b a = hypBisector h a b := by
  rw [hypBisector, hypBisector, algBisector_swap]
theorem spinalSphere_swap (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) :
    spinalSphere h b a = spinalSphere h a b := by
  rw [spinalSphere, spinalSphere, algBisector_swap]

theorem IsHermitianUnitary.projEquiv_mem_algBisector_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (a b : W) (p : Projectivization ℂ W) :
    projEquiv g p ∈ algBisector h (g a) (g b) ↔ p ∈ algBisector h a b := by
  induction p using Projectivization.ind with | h x hx =>
    rw [projEquiv_mk, mk_mem_algBisector_iff, mk_mem_algBisector_iff, bisectorPoly_unitary h hg]
theorem IsHermitianUnitary.image_algBisector {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (a b : W) :
    projEquiv g '' algBisector h a b = algBisector h (g a) (g b) :=
  image_equiv_eq_of_iff (projEquiv g) (hg.projEquiv_mem_algBisector_iff a b)
theorem IsHermitianUnitary.image_hypBisector {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {g : W ≃ₗ[ℂ] W} (hg : IsHermitianUnitary h g) (a b : W) :
    projEquiv g '' hypBisector h a b = hypBisector h (g a) (g b) := by
  rw [hypBisector, hypBisector, Set.image_inter (projEquiv g).injective,
    hg.image_algBisector a b, hg.image_CH2 hh]
theorem IsHermitianUnitary.image_spinalSphere {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (a b : W) :
    projEquiv g '' spinalSphere h a b = spinalSphere h (g a) (g b) := by
  rw [spinalSphere, spinalSphere, Set.image_inter (projEquiv g).injective,
    hg.image_algBisector a b, hg.image_boundaryCH2]

/-- Siegel–Heisenberg focus pairing `A_f(ζ, t) = H(ξ̂(ζ, t), f)`. -/
noncomputable def siegelFocusPairing (f : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) : ℂ :=
  siegelForm (siegelNullLift ζ t) f
theorem siegelFocusPairing_def (f : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    siegelFocusPairing f ζ t = siegelForm (siegelNullLift ζ t) f := by rfl

theorem siegelFocusPairing_formula (f : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    siegelFocusPairing f ζ t =
      ((-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2) * star (f 2) +
        ζ * star (f 1) + star (f 0) := by
  simp only [siegelFocusPairing_def, siegelForm_apply, siegelNullLift_zero, siegelNullLift_one,
    siegelNullLift_two, one_mul]

/-- Explicit spinal-sphere polynomial in the finite Siegel–Heisenberg chart. -/
theorem bisectorPoly_siegelNullLift (a b : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    bisectorPoly siegelForm a b (siegelNullLift ζ t) =
      siegelForm b b * siegelFocusPairing a ζ t * star (siegelFocusPairing a ζ t) -
        siegelForm a a * siegelFocusPairing b ζ t * star (siegelFocusPairing b ζ t) := by
  have hh := siegelForm_hasSignature21.isHermitian
  rw [bisectorPoly_def, ← hh.star_apply (siegelNullLift ζ t) a,
    ← hh.star_apply (siegelNullLift ζ t) b, ← siegelFocusPairing_def, ← siegelFocusPairing_def]
  ring

theorem mk_siegelNullLift_mem_spinalSphere_iff (a b : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    Projectivization.mk ℂ (siegelNullLift ζ t)
        (ne_zero_of_mem_VNull (siegelNullLift_mem_VNull ζ t)) ∈ spinalSphere siegelForm a b ↔
      siegelForm b b * siegelFocusPairing a ζ t * star (siegelFocusPairing a ζ t) -
        siegelForm a a * siegelFocusPairing b ζ t * star (siegelFocusPairing b ζ t) = 0 := by
  rw [mk_mem_spinalSphere_iff, bisectorPoly_siegelNullLift]
  exact ⟨fun h => h.1, fun h => ⟨h, siegelNullLift_mem_VNull ζ t⟩⟩

theorem siegelForm_infLift (f : Fin 3 → ℂ) : siegelForm siegelInfLift f = star (f 2) := by
  simp only [siegelForm_apply, siegelInfLift_zero, siegelInfLift_one, siegelInfLift_two,
    one_mul, zero_mul, add_zero]

/-- Explicit bisector polynomial at the Siegel point at infinity `ξ̂(∞) = (1, 0, 0)`. -/
theorem bisectorPoly_siegelInfLift (a b : Fin 3 → ℂ) :
    bisectorPoly siegelForm a b siegelInfLift =
      siegelForm b b * ((‖a 2‖ ^ 2 : ℝ) : ℂ) - siegelForm a a * ((‖b 2‖ ^ 2 : ℝ) : ℂ) := by
  have hh := siegelForm_hasSignature21.isHermitian
  rw [bisectorPoly_def, ← hh.star_apply siegelInfLift a, ← hh.star_apply siegelInfLift b,
    siegelForm_infLift, siegelForm_infLift, star_star, star_star]
  have h1 : star (a 2) * a 2 = ((‖a 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← scalarNorm_def, scalarNorm_complex]
  have h2 : star (b 2) * b 2 = ((‖b 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← scalarNorm_def, scalarNorm_complex]
  rw [h1, h2]; ring

theorem mk_siegelInfLift_mem_spinalSphere_iff (a b : Fin 3 → ℂ) :
    Projectivization.mk ℂ siegelInfLift
        (ne_zero_of_mem_VNull siegelInfLift_mem_VNull) ∈ spinalSphere siegelForm a b ↔
      siegelForm b b * ((‖a 2‖ ^ 2 : ℝ) : ℂ) - siegelForm a a * ((‖b 2‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [mk_mem_spinalSphere_iff, bisectorPoly_siegelInfLift]
  exact ⟨fun h => h.1, fun h => ⟨h, siegelInfLift_mem_VNull⟩⟩

end BisectorsAndSpinalSpheres

end

end Papers.arxiv_2606_26129
