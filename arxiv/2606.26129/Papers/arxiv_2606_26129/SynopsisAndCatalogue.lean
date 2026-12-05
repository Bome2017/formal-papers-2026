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

public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.StrataAndPairs
public import Papers.arxiv_2606_26129.TripleAndCycles
public import Papers.arxiv_2606_26129.TriangleTrigonometry
public import Papers.arxiv_2606_26129.CrossRatioAndCovariance
public import Papers.arxiv_2606_26129.HeisenbergContact
public import Papers.arxiv_2606_26129.BallKernelCalculus
public import Papers.arxiv_2606_26129.FiniteIncidence
public import Papers.arxiv_2606_26129.FiniteIncidenceF4

/-!
# Synopsis of the Calculus and Polynomial Identity Catalogue

Formalizes Section 20 ("Synopsis of the calculus") and Section 22 ("Polynomial identity
catalogue") of the source paper, together with concrete non-vacuity witnesses:

- **Section 20 — Theorem (Intrinsic invariant package)**: Projective strata, pair calculus,
  polar spread, triple phase, triangle trigonometry, cross-ratio calculus, boundary contact
  calculus (`synopsisHeisenbergKernel`), and ball kernel calculus, provided both as per-item
  theorems and via `intrinsic_invariant_package`.
- **Section 22 — Theorem (Denominator-cleared identity catalogue)**: All 12 polynomial and
  incidence catalogue entries, provided both as per-item theorems and via
  `denominator_cleared_identity_catalogue`.
- **Concrete non-vacuity witnesses**: `sig21_nonvacuity_witness` instantiating a non-degenerate
  interior triple in `(ℂ³, ballForm)` with positive Bergman distance and nonzero `gramDet3`,
  non-chain (`D_∂ ≠ 0`) and chain (`D_∂ = 0`) ideal triangles in `(ℂ³, siegelForm)`, and the
  `𝔽₄` unital witness.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_26129

public section

open scoped InnerProductSpace

/-! ## Section 20: Synopsis of the Calculus -/

section Section20Synopsis

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Synopsis Heisenberg boundary pair kernel matching the Section 20 sign convention:
`H(p, q) = -heisenbergKernel p q = (|ζ - η|² - i (t - s + 2 Im(ζ η*))) / 2`. -/
noncomputable def synopsisHeisenbergKernel (p q : ℂ × ℝ) : ℂ := -heisenbergKernel p q

theorem synopsisHeisenbergKernel_def :
    synopsisHeisenbergKernel = fun p q => -heisenbergKernel p q := by rfl
@[simp] theorem synopsisHeisenbergKernel_apply (p q : ℂ × ℝ) :
    synopsisHeisenbergKernel p q = -heisenbergKernel p q := by rfl
/-- Relation between the Section 20 synopsis kernel and `heisenbergKernel`. -/
theorem synopsisHeisenbergKernel_eq_neg_heisenbergKernel (p q : ℂ × ℝ) :
    synopsisHeisenbergKernel p q = -heisenbergKernel p q := synopsisHeisenbergKernel_apply p q

/-- Explicit Section 20 formula:
`H((ζ, t), (η, s)) = (|ζ - η|² - i (t - s + 2 Im(ζ η*))) / 2`. -/
theorem synopsisHeisenbergKernel_eq (ζ η : ℂ) (t s : ℝ) :
    synopsisHeisenbergKernel (ζ, t) (η, s) =
      (((‖ζ - η‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((t - s + 2 * (ζ * star η).im : ℝ) : ℂ)) / 2 := by
  rw [synopsisHeisenbergKernel_apply, heisenbergKernel_eq_norm_sub]; ring

/-- Left Heisenberg translations preserve `synopsisHeisenbergKernel`. -/
theorem synopsisHeisenbergKernel_leftMul (g p q : ℂ × ℝ) :
    synopsisHeisenbergKernel (heisenbergLeftMul g p) (heisenbergLeftMul g q) =
      synopsisHeisenbergKernel p q := by
  simp only [synopsisHeisenbergKernel_apply, heisenbergKernel_leftMul]
/-- Unit horizontal rotations preserve `synopsisHeisenbergKernel`. -/
theorem synopsisHeisenbergKernel_rot {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (p q : ℂ × ℝ) :
    synopsisHeisenbergKernel (heisenbergRot c s p) (heisenbergRot c s q) =
      synopsisHeisenbergKernel p q := by
  simp only [synopsisHeisenbergKernel_apply, heisenbergKernel_rot hc]
/-- Parabolic dilations `δ_r` scale `synopsisHeisenbergKernel` by `r²`. -/
theorem synopsisHeisenbergKernel_dil (r : ℝ) (p q : ℂ × ℝ) :
    synopsisHeisenbergKernel (heisenbergDil r p) (heisenbergDil r q) =
      ((r ^ 2 : ℝ) : ℂ) * synopsisHeisenbergKernel p q := by
  simp only [synopsisHeisenbergKernel_apply, heisenbergKernel_dil]; ring

/-- Section 20, Item 1 (Projective strata): `CH² = P(V_-)`, `∂CH² = P(V_0)`, and `P(V_+)` are
well-defined projective strata, and positive poles determine `L_p` and `C_p` projectively. -/
theorem synopsis_projective_strata {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) :
    (∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ CH2 h ↔ z ∈ VNeg h) ∧
    (∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ boundaryCH2 h ↔ z ∈ VNull h) ∧
    (∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ positivePoles h ↔ z ∈ VPos h) ∧
    (∀ {lam : ℂ}, lam ≠ 0 → ∀ p : W, complexGeodesic h (lam • p) = complexGeodesic h p) ∧
    (∀ {lam : ℂ}, lam ≠ 0 → ∀ p : W, boundaryChain h (lam • p) = boundaryChain h p) :=
  ⟨fun _ hz => mk_mem_CH2_iff hh hz, fun _ hz => mk_mem_boundaryCH2_iff hz,
   fun _ hz => mk_mem_positivePoles_iff hh hz, fun hlam p => complexGeodesic_smul hh hlam p,
   fun hlam p => boundaryChain_smul h hlam p⟩

/-- Section 20, Item 2 (Pair calculus): for non-null `z, w`, `pairInv` and `quadrance` are
scale-invariant, `q_H = 1 - η_H`, and `q_H h(z, z) h(w, w) = Δ_H(z, w)`. -/
theorem synopsis_pair_calculus (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {z w : W}
    (hz : h z z ≠ 0) (hw : h w w ≠ 0) :
    (∀ {lam mu : ℂ}, lam ≠ 0 → mu ≠ 0 →
      pairInv h (lam • z) (mu • w) = pairInv h z w ∧
      quadrance h (lam • z) (mu • w) = quadrance h z w) ∧
    pairInv h z w = h z w * h w z / (h z z * h w w) ∧
    quadrance h z w = 1 - pairInv h z w ∧
    quadrance h z w * (h z z * h w w) = gramDet2 h z w := by
  refine ⟨fun hlam hmu => ⟨pairInv_smul_complex h hlam hmu z w,
      quadrance_smul_complex h hlam hmu z w⟩, pairInv_def h z w, quadrance_def h z w, ?_⟩
  rw [quadrance_eq_gramDet2_div h hz hw, div_mul_cancel₀ _ (mul_ne_zero hz hw)]

/-- Section 20, Item 3 (Polar spread): for positive poles `p, q ∈ V_+`, `polarSpread` is the
scale-invariant determinant quotient `Δ_H(p, q) / (h(p, p) h(q, q))`, and for linearly
independent poles under signature `(2, 1)`, `Δ_H(p, q) = 0` detects boundary tangency. -/
theorem synopsis_polar_spread {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    polarSpread h p q = gramDet2 h p q / (h p p * h q q) ∧
    (∀ {lam mu : ℂ}, lam ≠ 0 → mu ≠ 0 → polarSpread h (lam • p) (mu • q) = polarSpread h p q) ∧
    ((boundaryChain h p ∩ boundaryChain h q).Nonempty ↔ gramDet2 h p q = 0) ∧
    ((gramDet2 h p q).re = 0 ↔
      ∃! x : Projectivization ℂ W, x ∈ boundaryChain h p ∩ boundaryChain h q) :=
  ⟨polarSpread_eq_gramDet2_div h (self_ne_zero_of_mem_VPos hp) (self_ne_zero_of_mem_VPos hq),
   fun hlam hmu => polarSpread_smul_complex h hlam hmu p q,
   chain_tangency_discriminator hh hp hq hli, (geodesic_position_zero_iff hh hp hq hli).1⟩

/-- Section 20, Item 4 (Triple phase): `T_H(z₁, z₂, z₃) = -h(z₁, z₂) h(z₂, z₃) h(z₃, z₁)` has a
scale-invariant projective phase class preserved under cyclic permutation and conjugated under
reversal. -/
theorem synopsis_triple_phase {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : W) :
    tripleProduct h z₁ z₂ z₃ = -(h z₁ z₂ * h z₂ z₃ * h z₃ z₁) ∧
    (∀ {l₁ l₂ l₃ : ℂ}, l₁ ≠ 0 → l₂ ≠ 0 → l₃ ≠ 0 →
      normalizedTriplePhase h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) =
        normalizedTriplePhase h z₁ z₂ z₃) ∧
    tripleProduct h z₁ z₂ z₃ = tripleProduct h z₂ z₃ z₁ ∧
    tripleProduct h z₁ z₃ z₂ = star (tripleProduct h z₁ z₂ z₃) ∧
    normalizedTriplePhase h z₁ z₂ z₃ = normalizedTriplePhase h z₂ z₃ z₁ ∧
    normalizedTriplePhase h z₁ z₃ z₂ = star (normalizedTriplePhase h z₁ z₂ z₃) := by
  refine ⟨tripleProduct_def h z₁ z₂ z₃,
    fun h₁ h₂ h₃ => normalizedTriplePhase_smul h h₁ h₂ h₃ z₁ z₂ z₃,
    tripleProduct_cycle h z₁ z₂ z₃, tripleProduct_reverse hh z₁ z₂ z₃, ?_, ?_⟩
  · rw [normalizedTriplePhase_def, normalizedTriplePhase_def, tripleProduct_cycle]
  · rw [normalizedTriplePhase_def, normalizedTriplePhase_def, tripleProduct_reverse hh,
      norm_star, star_div₀, Complex.star_def, Complex.conj_ofReal]

/-- Section 20, Item 5 (Triangle trigonometry): Hermitian triangle constraint, cyclic
vertex-spread law, and Pythagoras specializations on the nondegenerate triangle domain. -/
theorem synopsis_triangle_trigonometry {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₁ p₂ p₃ : W} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0)
    (h31 : gramDet2 h z₃ z₁ ≠ 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) (hp₂_ne : p₂ ≠ 0)
    (hp₂_span : p₂ ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W)) (hp₂_3 : h p₂ z₃ = 0)
    (hp₂_1 : h p₂ z₁ = 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) :
    (gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
      triangleOmega h z₁ z₂ z₃ * star (triangleOmega h z₁ z₂ z₃) =
        (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁)) ∧
    ((gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ * vertexSpread h p₂ p₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
        gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
        gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ * vertexSpread h p₁ p₂ =
          h z₃ z₃ * gramDet3 h z₁ z₂ z₃) ∧
      (quadrance h z₃ z₁ * quadrance h z₁ z₂ * vertexSpread h p₂ p₃ =
          quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ ∧
        quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
          quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ ∧
        quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ =
          gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) ∧
        gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
          quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 +
            triangleTheta h z₁ z₂ z₃)) ∧
    (h p₂ p₃ = 0 → quadrance h z₃ z₁ * quadrance h z₁ z₂ =
          quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
        gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃) ∧
    (h p₃ p₁ = 0 → quadrance h z₁ z₂ * quadrance h z₂ z₃ =
          quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
        gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃) ∧
    (h p₁ p₂ = 0 → quadrance h z₂ z₃ * quadrance h z₃ z₁ =
          quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
        gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃) :=
  ⟨hermitian_triangle_constraint hh ha₁ ha₂ ha₃,
   cyclic_hermitian_spread_law hh ha₁ ha₂ ha₃ hd h12 h23 h31 hp₁_ne hp₁_span hp₁_2 hp₁_3
     hp₂_ne hp₂_span hp₂_3 hp₂_1 hp₃_ne hp₃_span hp₃_1 hp₃_2,
   fun horth => cyclic_hermitian_pythagoras_v1 hh ha₁ ha₂ ha₃ hd h31 h12
     hp₂_ne hp₂_span hp₂_3 hp₂_1 hp₃_ne hp₃_span hp₃_1 hp₃_2 horth,
   fun horth => hermitian_pythagoras hh ha₁ ha₂ ha₃ hd h12 h23
     hp₃_ne hp₃_span hp₃_1 hp₃_2 hp₁_ne hp₁_span hp₁_2 hp₁_3 horth,
   fun horth => cyclic_hermitian_pythagoras_v3 hh ha₁ ha₂ ha₃ hd h23 h31
     hp₁_ne hp₁_span hp₁_2 hp₁_3 hp₂_ne hp₂_span hp₂_3 hp₂_1 horth⟩

/-- Section 20, Item 6 (Cross-ratio calculus): projective descent, scale invariance, endpoint
inversion, double-swap preservation, and ordered-pair conjugation. -/
theorem synopsis_cross_ratio_calculus {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {a b c d : W} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio h a b c d = h c a * h d b / (h d a * h c b) ∧
    projCrossRatio h (Projectivization.mk ℂ a ha) (Projectivization.mk ℂ b hb)
      (Projectivization.mk ℂ c hc) (Projectivization.mk ℂ d hd) = crossRatio h a b c d ∧
    (∀ {la lb lc ld : ℂ}, la ≠ 0 → lb ≠ 0 → lc ≠ 0 → ld ≠ 0 →
      crossRatio h (la • a) (lb • b) (lc • c) (ld • d) = crossRatio h a b c d) ∧
    crossRatio h a b d c = (crossRatio h a b c d)⁻¹ ∧
    crossRatio h b a c d = (crossRatio h a b c d)⁻¹ ∧
    crossRatio h b a d c = crossRatio h a b c d ∧
    crossRatio h c d a b = star (crossRatio h a b c d) :=
  ⟨crossRatio_def h a b c d, projCrossRatio_mk h a b c d ha hb hc hd,
   fun hla hlb hlc hld => crossRatio_smul_complex h hla hlb hlc hld a b c d,
   crossRatio_swap_cd h a b c d, crossRatio_swap_ab h a b c d,
   crossRatio_swap_both h a b c d, crossRatio_exchange hh a b c d⟩

/-- Section 20, Item 7 (Boundary contact calculus): Heisenberg pair kernel, contact form
`θ = dt + 2 (x dy - y dx)`, contact density `θ ∧ dθ = 4 dt ∧ dx ∧ dy`, translation and rotation
invariance, and parabolic `r²`-scaling under dilation. -/
theorem synopsis_boundary_contact_calculus :
    (∀ (ζ η : ℂ) (t s : ℝ), synopsisHeisenbergKernel (ζ, t) (η, s) =
      (((‖ζ - η‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((t - s + 2 * (ζ * star η).im : ℝ) : ℂ)) / 2) ∧
    (∀ g p q : ℂ × ℝ, synopsisHeisenbergKernel (heisenbergLeftMul g p) (heisenbergLeftMul g q) =
      synopsisHeisenbergKernel p q) ∧
    (∀ {c s : ℝ}, c ^ 2 + s ^ 2 = 1 → ∀ p q : ℂ × ℝ,
      synopsisHeisenbergKernel (heisenbergRot c s p) (heisenbergRot c s q) =
        synopsisHeisenbergKernel p q) ∧
    (∀ (r : ℝ) (p q : ℂ × ℝ), synopsisHeisenbergKernel (heisenbergDil r p) (heisenbergDil r q) =
      ((r ^ 2 : ℝ) : ℂ) * synopsisHeisenbergKernel p q) ∧
    (∀ p : Fin 3 → ℝ, heisenbergTheta p = dt p + (2 * p 0) • dy p - (2 * p 1) • dx p) ∧
    (∀ p : Fin 3 → ℝ, formWedge heisenbergTheta (extDeriv heisenbergTheta) p =
      (4 : ℝ) • (dt p).wedge ((dx p).wedge (dy p))) ∧
    (∀ g : Fin 3 → ℝ, formPullback (heisenbergLeftMulReal g) heisenbergTheta = heisenbergTheta) ∧
    (∀ {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
      formPullback (heisenbergRotReal c s) heisenbergTheta = heisenbergTheta) ∧
    (∀ (r : ℝ) (p : Fin 3 → ℝ),
      formPullback (heisenbergDilReal r) heisenbergTheta p = (r ^ 2) • heisenbergTheta p) :=
  ⟨synopsisHeisenbergKernel_eq, synopsisHeisenbergKernel_leftMul,
   fun hc p q => synopsisHeisenbergKernel_rot hc p q, synopsisHeisenbergKernel_dil,
   heisenbergTheta_def, heisenbergContactVolume, formPullback_heisenbergLeftMul_theta,
   fun hc => formPullback_heisenbergRot_theta hc, formPullback_heisenbergDil_theta⟩

/-- Section 20, Item 8 (Kernel calculus): power kernel, left-normalized phase/radial split,
automorphy covariance, and boundary limit matching the Heisenberg pair kernel. -/
theorem synopsis_kernel_calculus :
    (∀ (γ : ℝ) (z w : EuclideanSpace ℂ (Fin 2)),
      powerKernel γ z w = (1 - ⟪w, z⟫_ℂ) ^ (-(γ : ℂ))) ∧
    (∀ (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}, z ∈ Metric.ball 0 1 → w ∈ Metric.ball 0 1 →
      leftNormOverlap γ z w =
        (ballPhase z w) ^ (-(γ : ℂ)) * ((ballContrast z w : ℂ)) ^ (-(γ : ℂ))) ∧
    (∀ (g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (J : EuclideanSpace ℂ (Fin 2) → ℂ) (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)},
      z ∈ Metric.ball 0 1 → w ∈ Metric.ball 0 1 →
      g z ∈ Metric.ball 0 1 → g w ∈ Metric.ball 0 1 → J z ≠ 0 → J w ≠ 0 →
      ballBase (g z) (g w) = ballBase z w / (J z * star (J w)) →
      ballBase (g z) (g z) = ballBase z z / (J z * star (J z)) →
      powerKernel γ (g z) (g w) = (J z * star (J w)) ^ (γ : ℂ) * powerKernel γ z w ∧
      leftNormOverlap γ (g z) (g w) =
        (star (J w) / star (J z)) ^ (γ : ℂ) * leftNormOverlap γ z w ∧
      ballPhase (g z) (g w) =
        (((‖J z‖ * ‖J w‖ : ℝ) : ℂ) / (J z * star (J w))) * ballPhase z w ∧
      ballContrast (g z) (g w) = (‖J z‖ / ‖J w‖) * ballContrast z w) ∧
    (∀ (C : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)), (∀ Z W, siegelForm (C Z) (C W) = ballForm Z W) →
      ∀ {ζ η : EuclideanSpace ℂ (Fin 2)} {lam_ζ lam_η : ℂ} {p q : ℂ × ℝ},
        C (ballLift ζ) = lam_ζ • siegelNullLift p.1 p.2 →
        C (ballLift η) = lam_η • siegelNullLift q.1 q.2 →
        Filter.Tendsto (fun t : ℝ × ℝ => ballBase ((t.1 : ℂ) • ζ) ((t.2 : ℂ) • η)) (nhds (1, 1))
          (nhds ((lam_ζ * star lam_η) * synopsisHeisenbergKernel p q))) := by
  refine ⟨fun γ z w => by rw [powerKernel_def, ballBase_def, ballInner_def],
    fun γ {_ _} hz hw => leftNormOverlap_split γ hz hw,
    fun g J γ {_ _} hz hw hgz hgw hJz hJw hBase hBase_diag =>
      ⟨powerKernel_automorphy γ hz hw hgz hgw hJz hJw hBase,
       leftNormOverlap_automorphy γ hz hw hgz hgw hJz hJw hBase hBase_diag,
       ballPhase_automorphy hz hw hJz hJw hBase,
       ballContrast_automorphy hJz hJw hBase hBase_diag⟩,
    fun C hC {_ _ lam_ζ lam_η p q} hζ hη => ?_⟩
  have hlim := tendsto_ballBase_boundary_siegel hC hζ hη
  rw [show -(lam_ζ * star lam_η) * siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2) =
      (lam_ζ * star lam_η) * synopsisHeisenbergKernel p q by
    rw [synopsisHeisenbergKernel_apply, heisenbergKernel_def]; ring] at hlim
  exact hlim

/-- Section 20 — Theorem (Intrinsic invariant package): unified assembly of all eight projective
and coordinate calculus domains on a signature-`(2, 1)` Hermitian vector space `W`. -/
theorem intrinsic_invariant_package {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    ((∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ CH2 h ↔ z ∈ VNeg h) ∧
      (∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ boundaryCH2 h ↔ z ∈ VNull h) ∧
      (∀ (z : W) (hz : z ≠ 0), Projectivization.mk ℂ z hz ∈ positivePoles h ↔ z ∈ VPos h) ∧
      (∀ {lam : ℂ}, lam ≠ 0 → ∀ p : W, complexGeodesic h (lam • p) = complexGeodesic h p) ∧
      (∀ {lam : ℂ}, lam ≠ 0 → ∀ p : W, boundaryChain h (lam • p) = boundaryChain h p)) ∧
    (∀ {z w : W}, h z z ≠ 0 → h w w ≠ 0 →
      (∀ {lam mu : ℂ}, lam ≠ 0 → mu ≠ 0 → pairInv h (lam • z) (mu • w) = pairInv h z w ∧
        quadrance h (lam • z) (mu • w) = quadrance h z w) ∧
      pairInv h z w = h z w * h w z / (h z z * h w w) ∧
      quadrance h z w = 1 - pairInv h z w ∧
      quadrance h z w * (h z z * h w w) = gramDet2 h z w) ∧
    (∀ {p q : W}, p ∈ VPos h → q ∈ VPos h → LinearIndependent ℂ ![p, q] →
      polarSpread h p q = gramDet2 h p q / (h p p * h q q) ∧
      (∀ {lam mu : ℂ}, lam ≠ 0 → mu ≠ 0 → polarSpread h (lam • p) (mu • q) = polarSpread h p q) ∧
      ((boundaryChain h p ∩ boundaryChain h q).Nonempty ↔ gramDet2 h p q = 0)) ∧
    (∀ z₁ z₂ z₃ : W, tripleProduct h z₁ z₂ z₃ = -(h z₁ z₂ * h z₂ z₃ * h z₃ z₁) ∧
      (∀ {l₁ l₂ l₃ : ℂ}, l₁ ≠ 0 → l₂ ≠ 0 → l₃ ≠ 0 →
        normalizedTriplePhase h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) =
          normalizedTriplePhase h z₁ z₂ z₃) ∧
      tripleProduct h z₁ z₂ z₃ = tripleProduct h z₂ z₃ z₁ ∧
      tripleProduct h z₁ z₃ z₂ = star (tripleProduct h z₁ z₂ z₃)) ∧
    (∀ {z₁ z₂ z₃ : W}, h z₁ z₁ ≠ 0 → h z₂ z₂ ≠ 0 → h z₃ z₃ ≠ 0 →
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
          quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 +
            triangleTheta h z₁ z₂ z₃ ∧
        triangleOmega h z₁ z₂ z₃ * star (triangleOmega h z₁ z₂ z₃) =
          (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁)) ∧
    (∀ {a b c d : W} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0),
      projCrossRatio h (Projectivization.mk ℂ a ha) (Projectivization.mk ℂ b hb)
        (Projectivization.mk ℂ c hc) (Projectivization.mk ℂ d hd) = crossRatio h a b c d ∧
      crossRatio h a b d c = (crossRatio h a b c d)⁻¹ ∧
      crossRatio h b a c d = (crossRatio h a b c d)⁻¹ ∧
      crossRatio h b a d c = crossRatio h a b c d ∧
      crossRatio h c d a b = star (crossRatio h a b c d)) ∧
    (∀ (ζ η : ℂ) (t s : ℝ), synopsisHeisenbergKernel (ζ, t) (η, s) =
      (((‖ζ - η‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((t - s + 2 * (ζ * star η).im : ℝ) : ℂ)) / 2) ∧
    (∀ (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}, z ∈ Metric.ball 0 1 → w ∈ Metric.ball 0 1 →
      leftNormOverlap γ z w =
        (ballPhase z w) ^ (-(γ : ℂ)) * ((ballContrast z w : ℂ)) ^ (-(γ : ℂ))) :=
  ⟨synopsis_projective_strata hh.isHermitian, fun {_ _} hz hw => synopsis_pair_calculus h hz hw,
   fun {_ _} hp hq hli =>
     let hps := synopsis_polar_spread hh hp hq hli; ⟨hps.1, hps.2.1, hps.2.2.1⟩,
   fun z₁ z₂ z₃ =>
     let htp := synopsis_triple_phase hh.isHermitian z₁ z₂ z₃
     ⟨htp.1, htp.2.1, htp.2.2.1, htp.2.2.2.1⟩,
   fun {_ _ _} ha₁ ha₂ ha₃ => hermitian_triangle_constraint hh.isHermitian ha₁ ha₂ ha₃,
   fun {_ _ _ _} ha hb hc hd =>
     let hcr := synopsis_cross_ratio_calculus hh.isHermitian ha hb hc hd
     ⟨hcr.2.1, hcr.2.2.2.1, hcr.2.2.2.2.1, hcr.2.2.2.2.2.1, hcr.2.2.2.2.2.2⟩,
   synopsisHeisenbergKernel_eq, fun γ {_ _} hz hw => leftNormOverlap_split γ hz hw⟩

end Section20Synopsis

/-! ## Section 22: Polynomial Identity Catalogue -/
section Section22Catalogue
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Section 22, Item 1 (Two-point Gram): `Δ_H(z, w) = h(z, z) h(w, w) - h(z, w) h(w, z)` and
`q_H(z, w) h(z, z) h(w, w) = Δ_H(z, w)` for non-null `z, w`. -/
theorem catalogue_two_point_gram (h : V →ₗ[K] V →ₗ⋆[K] K) {z w : V}
    (hz : h z z ≠ 0) (hw : h w w ≠ 0) :
    gramDet2 h z w = h z z * h w w - h z w * h w z ∧
    quadrance h z w * (h z z * h w w) = gramDet2 h z w :=
  ⟨gramDet2_def h z w, by
    rw [quadrance_eq_gramDet2_div h hz hw, div_mul_cancel₀ _ (mul_ne_zero hz hw)]⟩
/-- Section 22, Item 2 (Three-point Gram):
`D₁₂₃ = a₁ a₂ a₃ - a₃ h₁₂ h₂₁ - a₁ h₂₃ h₃₂ - a₂ h₃₁ h₁₃ + τ + star τ`. -/
theorem catalogue_three_point_gram {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ =
      h z₁ z₁ * h z₂ z₂ * h z₃ z₃ - h z₃ z₃ * (h z₁ z₂ * h z₂ z₁) -
        h z₁ z₁ * (h z₂ z₃ * h z₃ z₂) - h z₂ z₂ * (h z₃ z₁ * h z₁ z₃) +
        h z₁ z₂ * h z₂ z₃ * h z₃ z₁ + star (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) :=
  gramDet3_eq_three_point_identity hh z₁ z₂ z₃
/-- Section 22, Item 3 (Triangle constraint): denominator-cleared `D₁₂₃` identity and
`Ω₁₂₃ * star Ω₁₂₃ = (1 - q₁₂) (1 - q₂₃) (1 - q₃₁)`. -/
theorem catalogue_triangle_constraint {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0) :
    gramDet3 h z₁ z₂ z₃ = (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) *
        (quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 +
          triangleTheta h z₁ z₂ z₃) ∧
      triangleOmega h z₁ z₂ z₃ * star (triangleOmega h z₁ z₂ z₃) =
        (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁) := by
  have htc := hermitian_triangle_constraint hh ha₁ ha₂ ha₃
  exact ⟨by rw [← htc.1, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃)], htc.2⟩
omit [StarRing K] in
private theorem span_triple_cycle_local (z₁ z₂ z₃ : V) :
    Submodule.span K ({z₁, z₂, z₃} : Set V) = Submodule.span K ({z₂, z₃, z₁} : Set V) := by
  congr 1; ext x; simp [or_comm, or_left_comm]
/-- Section 22, Item 4 (Spread numerators): for all three cyclic vertices `(i, j, k)`,
`Σ_i = a_i D₁₂₃` and equivalently `Δ_{ji} Δ_{ik} s_i = a_i D₁₂₃`. -/
theorem catalogue_spread_numerators {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₁ p₂ p₃ : V} (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (h23 : gramDet2 h z₂ z₃ ≠ 0) (h31 : gramDet2 h z₃ z₁ ≠ 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) (hp₂_ne : p₂ ≠ 0)
    (hp₂_span : p₂ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₂_3 : h p₂ z₃ = 0)
    (hp₂_1 : h p₂ z₁ = 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) :
    (spreadNum1 h z₁ z₂ z₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
      spreadNum2 h z₁ z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      spreadNum3 h z₁ z₂ z₃ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃) ∧
    (gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ * vertexSpread h p₂ p₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ * vertexSpread h p₁ p₂ =
        h z₃ z₃ * gramDet3 h z₁ z₂ z₃) := by
  have hd231 : gramDet3 h z₂ z₃ z₁ ≠ 0 := by rwa [← gramDet3_cycle hh z₁ z₂ z₃]
  have hd312 : gramDet3 h z₃ z₁ z₂ ≠ 0 := by rwa [← gramDet3_cycle hh z₂ z₃ z₁]
  have hsp231 := span_triple_cycle_local (K := K) z₁ z₂ z₃
  have hsp312 := hsp231.trans (span_triple_cycle_local (K := K) z₂ z₃ z₁)
  have hcl2 := hermitian_cross_law_cleared hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3
  have hcl1 := hermitian_cross_law_cleared hh hd312 h31 h12 hp₂_ne (hsp312 ▸ hp₂_span)
    hp₂_3 hp₂_1 hp₃_ne (hsp312 ▸ hp₃_span) hp₃_1 hp₃_2
  have hcl3 := hermitian_cross_law_cleared hh hd231 h23 h31 hp₁_ne (hsp231 ▸ hp₁_span)
    hp₁_2 hp₁_3 hp₂_ne (hsp231 ▸ hp₂_span) hp₂_3 hp₂_1
  rw [← gramDet3_cycle hh z₂ z₃ z₁, ← gramDet3_cycle hh z₁ z₂ z₃] at hcl1
  rw [← gramDet3_cycle hh z₁ z₂ z₃] at hcl3
  exact ⟨⟨spreadNum1_eq hh z₁ z₂ z₃, spreadNum2_eq hh z₁ z₂ z₃, spreadNum3_eq hh z₁ z₂ z₃⟩,
    ⟨hcl1, hcl2, hcl3⟩⟩
/-- Section 22, Item 5 (Pythagoras): if the two side polars meeting at `z_i` satisfy `s_i = 1`,
then `Δ_{ji} Δ_{ik} = a_i D₁₂₃`. -/
theorem catalogue_pythagoras {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₃ p₁ : V} (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (h23 : gramDet2 h z₂ z₃ ≠ 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) (hs : vertexSpread h p₃ p₁ = 1) :
    gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ := by
  have hcl := hermitian_cross_law_cleared hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3
  rwa [hs, mul_one] at hcl
/-- Section 22, Item 7 (Cross-ratio symmetries): all eight denominator-cleared numerator and
denominator laws and all four quotient laws where numerators and denominators are nonzero. -/
theorem catalogue_cross_ratio_symmetries {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (a b c d : V) :
    (crossRatioNum h a b d c = crossRatioDen h a b c d ∧
      crossRatioDen h a b d c = crossRatioNum h a b c d ∧
      crossRatioNum h b a c d = crossRatioDen h a b c d ∧
      crossRatioDen h b a c d = crossRatioNum h a b c d ∧
      crossRatioNum h b a d c = crossRatioNum h a b c d ∧
      crossRatioDen h b a d c = crossRatioDen h a b c d ∧
      crossRatioNum h c d a b = star (crossRatioNum h a b c d) ∧
      crossRatioDen h c d a b = star (crossRatioDen h a b c d)) ∧
    (crossRatioNum h a b c d ≠ 0 → crossRatioDen h a b c d ≠ 0 →
      crossRatio h a b c d * crossRatio h a b d c = 1 ∧
      crossRatio h a b c d * crossRatio h b a c d = 1) ∧
    crossRatio h b a d c = crossRatio h a b c d ∧
    crossRatio h c d a b = star (crossRatio h a b c d) := by
  refine ⟨⟨crossRatioNum_swap_cd h a b c d, crossRatioDen_swap_cd h a b c d,
      crossRatioNum_swap_ab h a b c d, crossRatioDen_swap_ab h a b c d,
      crossRatioNum_swap_both h a b c d, crossRatioDen_swap_both h a b c d,
      crossRatioNum_exchange hh a b c d, crossRatioDen_exchange hh a b c d⟩,
    fun hN hD => ?_, crossRatio_swap_both h a b c d, crossRatio_exchange hh a b c d⟩
  have hX : crossRatio h a b c d ≠ 0 := by
    rw [crossRatio_def, ← crossRatioNum_def, ← crossRatioDen_def]; exact div_ne_zero hN hD
  exact ⟨by rw [crossRatio_swap_cd h a b c d, mul_inv_cancel₀ hX],
    by rw [crossRatio_swap_ab h a b c d, mul_inv_cancel₀ hX]⟩

section ComplexCatalogueEntries
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Section 22, Item 6 (Ideal chain test): for pairwise transverse boundary representatives
`ξ₁, ξ₂, ξ₃`, `D_∂ = h₁₂ h₂₃ h₃₁ + star (h₁₂ h₂₃ h₃₁)`, and they lie on one chain iff
`D_∂ = 0`. -/
theorem catalogue_ideal_chain_test {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ₁ ξ₂ ξ₃ : W} (hIdeal : IsIdealTriangle h ξ₁ ξ₂ ξ₃) :
    gramDet3 h ξ₁ ξ₂ ξ₃ = h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁ + star (h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁) ∧
      ((∃ p ∈ VPos h,
          Projectivization.mk ℂ ξ₁ (ne_zero_of_mem_VNull hIdeal.mem_VNull₁) ∈ boundaryChain h p ∧
          Projectivization.mk ℂ ξ₂ (ne_zero_of_mem_VNull hIdeal.mem_VNull₂) ∈ boundaryChain h p ∧
          Projectivization.mk ℂ ξ₃ (ne_zero_of_mem_VNull hIdeal.mem_VNull₃) ∈ boundaryChain h p) ↔
        gramDet3 h ξ₁ ξ₂ ξ₃ = 0) :=
  ⟨(ideal_triangle_gramDet3 hh.isHermitian hIdeal).2, (ideal_triangle_chain_test hh hIdeal).1⟩
/-- Section 22, Item 8 (Chain incidence and tangency): `[x] ∈ L_p ↔ h(x, p) = 0`,
`[ξ] ∈ C_p ↔ h(ξ, p) = 0`, and for independent positive poles `p, q`, `C_p` is tangent to `C_q`
iff `Δ_H(p, q) = 0`. -/
theorem catalogue_chain_incidence_and_tangency {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h)
    (hli : LinearIndependent ℂ ![p, q]) :
    (∀ {x : W} (hx : x ∈ VNeg h),
      Projectivization.mk ℂ x (ne_zero_of_mem_VNeg hx) ∈ complexGeodesic h p ↔ h x p = 0) ∧
    (∀ {ξ : W} (hξ : ξ ∈ VNull h),
      Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ∈ boundaryChain h p ↔ h ξ p = 0) ∧
    ((boundaryChain h p ∩ boundaryChain h q).Nonempty ↔ gramDet2 h p q = 0) := by
  refine ⟨fun hx => ?_, fun hξ => ?_, chain_tangency_discriminator hh hp hq hli⟩
  · rw [mk_mem_complexGeodesic_iff hh.isHermitian, mem_hermOrth_iff]
    exact ⟨fun h0 => h0.1, fun h0 => ⟨h0, hx⟩⟩
  · rw [mk_mem_boundaryChain_iff, mem_hermOrth_iff]
    exact ⟨fun h0 => h0.1, fun h0 => ⟨h0, hξ⟩⟩
/-- Section 22, Item 9 (Unique chain through a boundary pair): for distinct boundary points
`[ξ] ≠ [η]`, `span {ξ, η}⊥` is a 1-dimensional positive line whose generator `p` is the unique
pole with `h(ξ, p) = h(η, p) = 0`. -/
theorem catalogue_unique_chain_through_boundary_pair {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {ξ η : W} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h)
    (hne : Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη)) :
    Module.finrank ℂ (hermOrthSubmodule h (Submodule.span ℂ ({ξ, η} : Set W))) = 1 ∧
    (∀ {p : W}, p ≠ 0 → p ∈ hermOrthSubmodule h (Submodule.span ℂ ({ξ, η} : Set W)) →
      p ∈ VPos h ∧ h ξ p = 0 ∧ h η p = 0) ∧
    (∃! P : Projectivization ℂ W, P ∈ positivePoles h ∧ ∃ (p : W) (hp : p ≠ 0),
      P = Projectivization.mk ℂ p hp ∧ h ξ p = 0 ∧ h η p = 0) := by
  have hli := (linearIndependent_pair_iff_mk_ne (ne_zero_of_mem_VNull hξ)
    (ne_zero_of_mem_VNull hη)).mpr hne
  refine ⟨finrank_hermOrthSubmodule_span_pair hh hli, fun hp hp_mem => ?_, ?_⟩
  · have hmem := (unique_chain_pole_mem_hermOrthSubmodule hh hξ hη hp hne).mpr hp_mem
    exact ⟨hmem.1, (mem_hermOrth_iff h _ ξ).mp ((mk_mem_boundaryChain_iff _).mp hmem.2.1).1,
      (mem_hermOrth_iff h _ η).mp ((mk_mem_boundaryChain_iff _).mp hmem.2.2).1⟩
  · obtain ⟨P, ⟨hP_pos, p, hp, hP_eq, hcξ, hcη⟩, huniq⟩ :=
      unique_chain_through_boundary_points hh hξ hη hne
    refine ⟨P, ⟨hP_pos, p, hp, hP_eq,
      (mem_hermOrth_iff h p ξ).mp ((mk_mem_boundaryChain_iff _).mp hcξ).1,
      (mem_hermOrth_iff h p η).mp ((mk_mem_boundaryChain_iff _).mp hcη).1⟩, ?_⟩
    rintro P' ⟨hP'_pos, p', hp', hP'_eq, hoξ, hoη⟩
    exact huniq P' ⟨hP'_pos, p', hp', hP'_eq,
      (mk_mem_boundaryChain_iff _).mpr ⟨(mem_hermOrth_iff h p' ξ).mpr hoξ, hξ⟩,
      (mk_mem_boundaryChain_iff _).mpr ⟨(mem_hermOrth_iff h p' η).mpr hoη, hη⟩⟩
/-- Section 22, Item 10 (Bisectors and spinal spheres): bisector polynomial `B_{a, b}(x)`,
algebraic bisector, spinal sphere restriction to `V_0`, and finite Heisenberg chart equation
`n_b A_a star A_a - n_a A_b star A_b = 0`. -/
theorem catalogue_bisectors_and_spinal_spheres (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (a b : W) :
    (∀ x : W, bisectorPoly h a b x = h x a * h a x * h b b - h x b * h b x * h a a) ∧
    (∀ {x : W} (hx : x ≠ 0),
      Projectivization.mk ℂ x hx ∈ algBisector h a b ↔ bisectorPoly h a b x = 0) ∧
    (∀ {x : W} (hx : x ≠ 0), Projectivization.mk ℂ x hx ∈ spinalSphere h a b ↔
      bisectorPoly h a b x = 0 ∧ x ∈ VNull h) ∧
    (∀ (a' b' : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ),
      Projectivization.mk ℂ (siegelNullLift ζ t)
          (ne_zero_of_mem_VNull (siegelNullLift_mem_VNull ζ t)) ∈
        spinalSphere siegelForm a' b' ↔
      siegelForm b' b' * siegelFocusPairing a' ζ t * star (siegelFocusPairing a' ζ t) -
        siegelForm a' a' * siegelFocusPairing b' ζ t * star (siegelFocusPairing b' ζ t) = 0) :=
  ⟨bisectorPoly_def h a b, fun hx => mk_mem_algBisector_iff h a b hx,
   fun hx => mk_mem_spinalSphere_iff h a b hx, mk_siegelNullLift_mem_spinalSphere_iff⟩
/-- Section 22, Item 11 (Kernel covariance): automorphy covariance of the ball base `B(z, w)`
and left-normalized base ratio `A_L(z, w)`. -/
theorem catalogue_kernel_covariance {g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {J : EuclideanSpace ℂ (Fin 2) → ℂ} {z w : EuclideanSpace ℂ (Fin 2)}
    (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w)))
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    ballBase (g z) (g w) = ballBase z w / (J z * star (J w)) ∧
    leftBaseRatio (g z) (g w) = (star (J z) / star (J w)) * leftBaseRatio z w :=
  ⟨hBase, leftBaseRatio_automorphy hJz hJw hBase hBase_diag⟩
end ComplexCatalogueEntries

/-- Section 22, Item 12 (Finite norm fibers and counts): finite boundary chart equation,
diagonalized Hermitian plane norm-fiber equation, and incidence double count
`q^2 (q^2 - q + 1) (q + 1) = (q^3 + 1) q^2`. -/
theorem catalogue_finite_norm_fibers_and_counts {h : V →ₗ[K] V →ₗ⋆[K] K}
    (hh : IsHermitianForm h) :
    (∀ x y : K, Projectivization.mk K ![x, y, 1] (fun h0 => one_ne_zero (congrFun h0 2)) ∈
      finiteBoundary (splitFiniteForm K) ↔ x + star x + y * star y = 0) ∧
    (∀ {e₁ e₂ : V}, h e₁ e₂ = 0 → ∀ u v : K,
      h (u • e₁ + v • e₂) (u • e₁ + v • e₂) =
        h e₁ e₁ * scalarNorm u + h e₂ e₂ * scalarNorm v) ∧
    (∀ {α β : K}, α ≠ 0 → ∀ r : K, α * scalarNorm r + β = 0 ↔ scalarNorm r = -(β / α)) ∧
    (∀ {q : ℕ}, 1 ≤ q → q ^ 2 * (q ^ 2 - q + 1) * (q + 1) = (q ^ 3 + 1) * q ^ 2) :=
  ⟨splitFiniteForm_chart_null_iff, fun horth u v => diagPlane_self_eq_norm_sum hh horth u v,
   fun hα r => diagPlane_null_norm_fiber hα r, fun hq => finite_incidence_double_count hq⟩

/-- Section 22 — Theorem (Denominator-cleared identity catalogue): unified summary assembling
all twelve catalogue entries. -/
theorem denominator_cleared_identity_catalogue {W : Type*} [AddCommGroup W] [Module ℂ W]
    {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    (∀ {z w : W}, h z z ≠ 0 → h w w ≠ 0 → gramDet2 h z w = h z z * h w w - h z w * h w z ∧
      quadrance h z w * (h z z * h w w) = gramDet2 h z w) ∧
    (∀ z₁ z₂ z₃ : W, gramDet3 h z₁ z₂ z₃ =
      h z₁ z₁ * h z₂ z₂ * h z₃ z₃ - h z₃ z₃ * (h z₁ z₂ * h z₂ z₁) -
        h z₁ z₁ * (h z₂ z₃ * h z₃ z₂) - h z₂ z₂ * (h z₃ z₁ * h z₁ z₃) +
        h z₁ z₂ * h z₂ z₃ * h z₃ z₁ + star (h z₁ z₂ * h z₂ z₃ * h z₃ z₁)) ∧
    (∀ {z₁ z₂ z₃ : W}, h z₁ z₁ ≠ 0 → h z₂ z₂ ≠ 0 → h z₃ z₃ ≠ 0 →
      gramDet3 h z₁ z₂ z₃ = (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) *
          (quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 +
            triangleTheta h z₁ z₂ z₃) ∧
        triangleOmega h z₁ z₂ z₃ * star (triangleOmega h z₁ z₂ z₃) =
          (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁)) ∧
    (∀ z₁ z₂ z₃ : W, spreadNum1 h z₁ z₂ z₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
      spreadNum2 h z₁ z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      spreadNum3 h z₁ z₂ z₃ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃) ∧
    (∀ {z₁ z₂ z₃ p₃ p₁ : W}, gramDet3 h z₁ z₂ z₃ ≠ 0 → gramDet2 h z₁ z₂ ≠ 0 →
      gramDet2 h z₂ z₃ ≠ 0 → p₃ ≠ 0 → p₃ ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W) →
      h p₃ z₁ = 0 → h p₃ z₂ = 0 → p₁ ≠ 0 → p₁ ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W) →
      h p₁ z₂ = 0 → h p₁ z₃ = 0 → vertexSpread h p₃ p₁ = 1 →
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃) ∧
    (∀ {ξ₁ ξ₂ ξ₃ : W}, IsIdealTriangle h ξ₁ ξ₂ ξ₃ →
      gramDet3 h ξ₁ ξ₂ ξ₃ = h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁ + star (h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁)) ∧
    (∀ a b c d : W, crossRatioNum h a b d c = crossRatioDen h a b c d ∧
      crossRatioDen h a b d c = crossRatioNum h a b c d ∧
      crossRatioNum h b a c d = crossRatioDen h a b c d ∧
      crossRatioDen h b a c d = crossRatioNum h a b c d ∧
      crossRatioNum h b a d c = crossRatioNum h a b c d ∧
      crossRatioDen h b a d c = crossRatioDen h a b c d ∧
      crossRatioNum h c d a b = star (crossRatioNum h a b c d) ∧
      crossRatioDen h c d a b = star (crossRatioDen h a b c d)) ∧
    (∀ {p q : W}, p ∈ VPos h → q ∈ VPos h → LinearIndependent ℂ ![p, q] →
      ((boundaryChain h p ∩ boundaryChain h q).Nonempty ↔ gramDet2 h p q = 0)) ∧
    (∀ {ξ η : W} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h),
      Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
        Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη) →
      Module.finrank ℂ (hermOrthSubmodule h (Submodule.span ℂ ({ξ, η} : Set W))) = 1) ∧
    (∀ a b x : W, bisectorPoly h a b x = h x a * h a x * h b b - h x b * h b x * h a a) ∧
    (∀ {g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
      {J : EuclideanSpace ℂ (Fin 2) → ℂ} {z w : EuclideanSpace ℂ (Fin 2)},
      J z ≠ 0 → J w ≠ 0 → ballBase (g z) (g w) = ballBase z w / (J z * star (J w)) →
      ballBase (g z) (g z) = ballBase z z / (J z * star (J z)) →
      leftBaseRatio (g z) (g w) = (star (J z) / star (J w)) * leftBaseRatio z w) ∧
    (∀ {q : ℕ}, 1 ≤ q → q ^ 2 * (q ^ 2 - q + 1) * (q + 1) = (q ^ 3 + 1) * q ^ 2) :=
  ⟨fun {_ _} hz hw => catalogue_two_point_gram h hz hw, catalogue_three_point_gram hh.isHermitian,
   fun {_ _ _} ha₁ ha₂ ha₃ => catalogue_triangle_constraint hh.isHermitian ha₁ ha₂ ha₃,
   fun z₁ z₂ z₃ => ⟨spreadNum1_eq hh.isHermitian z₁ z₂ z₃, spreadNum2_eq hh.isHermitian z₁ z₂ z₃,
     spreadNum3_eq hh.isHermitian z₁ z₂ z₃⟩,
   @catalogue_pythagoras _ _ _ _ _ _ _ hh.isHermitian,
   fun {_ _ _} hIdeal => (ideal_triangle_gramDet3 hh.isHermitian hIdeal).2,
   fun a b c d => (catalogue_cross_ratio_symmetries hh.isHermitian a b c d).1,
   @chain_tangency_discriminator _ _ _ _ hh,
   fun {_ _} hξ hη hne => (catalogue_unique_chain_through_boundary_pair hh hξ hη hne).1,
   bisectorPoly_def h,
   fun {_ _ _ _} hJz hJw hBase hBase_diag => leftBaseRatio_automorphy hJz hJw hBase hBase_diag,
   fun {_} hq => finite_incidence_double_count hq⟩
end Section22Catalogue

/-! ## Concrete Non-Vacuity Witnesses -/
section ConcreteNonVacuityWitness

/-- Concrete non-vacuity witness confirming that the signature-`(2, 1)` hypotheses hold jointly
on genuine non-degenerate configurations: an interior triple in `(ℂ³, ballForm)` with nonzero
pairings, nonzero triple product, positive Bergman distance, and nonzero `gramDet3`; both a
non-chain (`D_∂ ≠ 0`) and a chain (`D_∂ = 0`) ideal triangle in `(ℂ³, siegelForm)`; and the
`𝔽₄` unital counts and triangle witness. -/
theorem sig21_nonvacuity_witness :
    (∃ z₁ z₂ z₃ : Fin 3 → ℂ, z₁ ∈ VNeg ballForm ∧ z₂ ∈ VNeg ballForm ∧ z₃ ∈ VNeg ballForm ∧
      ballForm z₁ z₂ ≠ 0 ∧ ballForm z₂ z₃ ≠ 0 ∧ ballForm z₃ z₁ ≠ 0 ∧
      tripleProduct ballForm z₁ z₂ z₃ ≠ 0 ∧ 0 < bergmanDist ballForm z₁ z₂ ∧
      gramDet3 ballForm z₁ z₂ z₃ ≠ 0) ∧
    (∃ ξ₁ ξ₂ ξ₃ : Fin 3 → ℂ,
      IsIdealTriangle siegelForm ξ₁ ξ₂ ξ₃ ∧ gramDet3 siegelForm ξ₁ ξ₂ ξ₃ ≠ 0) ∧
    (∃ η₁ η₂ η₃ : Fin 3 → ℂ,
      IsIdealTriangle siegelForm η₁ η₂ η₃ ∧ gramDet3 siegelForm η₁ η₂ η₃ = 0) ∧
    (Nat.card (finiteBoundary (diagHermForm F4)) = 9 ∧
      Nat.card (finitePoles (diagHermForm F4)) = 12 ∧
      tripleProduct (diagHermForm F4) (f4TriangleU F4) (f4TriangleV F4)
        (f4TriangleW F4.omega) = 1) := by
  refine ⟨?_, ?_, ?_,
    ⟨f4_concrete_witness.1, f4_concrete_witness.2.1, f4_concrete_witness.2.2.2.2.2⟩⟩
  · let z₁ : Fin 3 → ℂ := ![0, 0, 1]; let z₂ : Fin 3 → ℂ := ![(1 / 2 : ℂ), 0, 1]
    let z₃ : Fin 3 → ℂ := ![Complex.I / 2, (1 / 2 : ℂ), 1]
    have h11 : ballForm z₁ z₁ = -1 := by simp [z₁, ballForm_apply]
    have h22 : ballForm z₂ z₂ = -(3 / 4 : ℂ) := by simp [z₂, ballForm_apply]; norm_num
    have h33 : ballForm z₃ z₃ = -(1 / 2 : ℂ) := by
      simp [z₃, ballForm_apply]; ring_nf; simp [Complex.I_sq]; norm_num
    have h12 : ballForm z₁ z₂ = -1 := by simp [z₁, z₂, ballForm_apply]
    have h21 : ballForm z₂ z₁ = -1 := by simp [z₁, z₂, ballForm_apply]
    have h23 : ballForm z₂ z₃ = -1 - Complex.I / 4 := by simp [z₂, z₃, ballForm_apply]; ring
    have h32 : ballForm z₃ z₂ = -1 + Complex.I / 4 := by simp [z₂, z₃, ballForm_apply]; ring
    have h31 : ballForm z₃ z₁ = -1 := by simp [z₁, z₃, ballForm_apply]
    have h13 : ballForm z₁ z₃ = -1 := by simp [z₁, z₃, ballForm_apply]
    have hT : tripleProduct ballForm z₁ z₂ z₃ = 1 + Complex.I / 4 := by
      rw [tripleProduct_def, h12, h23, h31]; ring
    have hD : gramDet3 ballForm z₁ z₂ z₃ = -(1 / 16 : ℂ) := by
      rw [gramDet3_eq_three_point_identity ballForm_hasSignature21.isHermitian,
        h11, h22, h33, h12, h21, h23, h32, h31, h13]; simp; ring_nf; simp [Complex.I_sq]; norm_num
    have hdist : 0 < bergmanDist ballForm z₁ z₂ := by
      rw [bergmanDist_def, show pairInv ballForm z₁ z₂ = (4 / 3 : ℂ) by
        rw [pairInv_def, h12, h21, h11, h22]; norm_num,
        show ((4 / 3 : ℂ)).re = (4 / 3 : ℝ) by norm_num]
      have hgt1 : (1 : ℝ) < Real.sqrt (4 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hne0 : Real.arcosh (Real.sqrt (4 / 3)) ≠ 0 := fun h0 => by
        have hc := Real.cosh_arcosh (le_of_lt hgt1); rw [h0, Real.cosh_zero] at hc; linarith
      linarith [lt_of_le_of_ne (Real.arcosh_nonneg (le_of_lt hgt1)) hne0.symm]
    refine ⟨z₁, z₂, z₃, (mem_VNeg_iff _ _).mpr (by rw [h11]; norm_num),
      (mem_VNeg_iff _ _).mpr (by rw [h22]; norm_num),
      (mem_VNeg_iff _ _).mpr (by rw [h33]; norm_num), by rw [h12]; norm_num,
      fun h0 => by have hre := congrArg Complex.re h0; simp [h23] at hre, by rw [h31]; norm_num,
      fun h0 => by have hre := congrArg Complex.re h0; simp [hT] at hre, hdist,
      by rw [hD]; norm_num⟩
  · let ξ₁ := siegelInfLift; let ξ₂ := siegelNullLift 0 0; let ξ₃ := siegelNullLift 1 1
    have h12 : siegelForm ξ₁ ξ₂ = 1 := by simp [ξ₁, ξ₂, siegelInfLift_def, siegelNullLift_def]
    have h23 : siegelForm ξ₂ ξ₃ = (-1 - Complex.I) / 2 := by
      simp [ξ₂, ξ₃, siegelNullLift_def]; ring
    have h31 : siegelForm ξ₃ ξ₁ = 1 := by simp [ξ₁, ξ₃, siegelInfLift_def, siegelNullLift_def]
    have hIdeal : IsIdealTriangle siegelForm ξ₁ ξ₂ ξ₃ := (isIdealTriangle_iff ..).mpr
      ⟨siegelInfLift_mem_VNull, siegelNullLift_mem_VNull 0 0, siegelNullLift_mem_VNull 1 1,
       by rw [h12]; norm_num, fun h0 => by have hre := congrArg Complex.re h0; simp [h23] at hre,
       by rw [h31]; norm_num⟩
    have hD : gramDet3 siegelForm ξ₁ ξ₂ ξ₃ = -1 := by
      rw [(ideal_triangle_gramDet3 siegelForm_hasSignature21.isHermitian hIdeal).2, h12, h23, h31]
      simp; ring
    exact ⟨ξ₁, ξ₂, ξ₃, hIdeal, by rw [hD]; norm_num⟩
  · let η₁ := siegelInfLift; let η₂ := siegelNullLift 0 0; let η₃ := siegelNullLift 0 1
    have h12 : siegelForm η₁ η₂ = 1 := by simp [η₁, η₂, siegelInfLift_def, siegelNullLift_def]
    have h23 : siegelForm η₂ η₃ = -Complex.I / 2 := by simp [η₂, η₃, siegelNullLift_def]
    have h31 : siegelForm η₃ η₁ = 1 := by simp [η₁, η₃, siegelInfLift_def, siegelNullLift_def]
    have hIdeal : IsIdealTriangle siegelForm η₁ η₂ η₃ := (isIdealTriangle_iff ..).mpr
      ⟨siegelInfLift_mem_VNull, siegelNullLift_mem_VNull 0 0, siegelNullLift_mem_VNull 0 1,
       by rw [h12]; norm_num, fun h0 => by have him := congrArg Complex.im h0; simp [h23] at him,
       by rw [h31]; norm_num⟩
    have hD : gramDet3 siegelForm η₁ η₂ η₃ = 0 := by
      rw [(ideal_triangle_gramDet3 siegelForm_hasSignature21.isHermitian hIdeal).2, h12, h23, h31]
      simp; ring
    exact ⟨η₁, η₂, η₃, hIdeal, hD⟩

end ConcreteNonVacuityWitness

end

end Papers.arxiv_2606_26129
