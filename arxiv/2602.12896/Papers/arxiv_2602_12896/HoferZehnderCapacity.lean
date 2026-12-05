module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Geometry.Symplectic.Capacity.AlmostExistence
public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Topology.FiberBundle.Separation

import Mathlib.Topology.MetricSpace.Basic

/-!
# Hofer–Zehnder Capacity of Disk Cotangent Bundles and Contractible Almost-Existence

Lean 4 formalization of the quantitative symplectic results in Johanna Bimmermann's
contribution (`Contributions/Bimmermann.tex`, lines 14–33,
87–121) and Jean-François Barraud, Mihai Damian, Vincent Humilière, and Alexandru Oancea's
contribution (`Contributions/Oancea.tex`, lines 14, 29) to
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`):

1. **Fiberwise scaling of disk cotangent bundles (`Bimmermann.tex`, lines 24–33)**:
   - Radius-`R` disk cotangent bundle `codiscBundleOfRadius I M R = { z ∈ T*M | ‖z.2‖ ≤ R }`
     and fiberwise dilation `fiberScale I M R : T*M → T*M`, `(q, p) ↦ (q, R • p)`.
   - `fiberScale I M R` pulls back the Liouville form `λ` to `R • λ`
     (`mpullback_fiberScale_liouvilleForm`) and `ω_can = -dλ` to `R • ω_can`
     (`mpullback_fiberScale_symplecticForm`), yielding a diffeomorphism
     `(D*_R M, ω_can) ≅ (D*_1 M, R ω_can)` (`fiberScaleDiffeomorph`,
     `image_fiberScale_codiscBundle`).
   - Consequently, for all `R > 0`, `c^0_HZ(D*_R M, ω_can) = R * c^0_HZ(D*_1 M, ω_can)`
     (`contractibleHZCapacity_codiscBundleOfRadius`), reducing finiteness for `D*_R M` to `D*_1 M`.
2. **Ruled-surface Hodge-index Lagrangian obstruction (`Bimmermann.tex`, lines 87–95)**:
   - On `H²(Σ; ℝ) ≃ ℝ × W` equipped with the signature-`(1, b⁻)` Hodge-index intersection pairing
     `hodgeIndexIntersectionForm c` (`Q (t₁, w₁) (t₂, w₂) = c t₁ t₂ - ⟪w₁, w₂⟫`), any class
     orthogonal to the Kähler class `kahlerIntersectionClass W = (1, 0)` has non-positive
     self-intersection (`hodgeIndexIntersectionForm_nonpos_of_orthogonal`).
   - Since a closed orientable surface of genus `g ≥ 2` has Euler characteristic `2 - 2 g` and
     Lagrangian self-intersection `[N]² = -χ(N) = 2 g - 2 > 0`, no class representing `[N]` can
     be orthogonal to `[ω]` (`lagrangian_surface_ruled_embedding_obstruction`).
3. **Free loop space homology & pair-of-pants product obstruction
   (`Bimmermann.tex`, lines 104–121)**:
   - Direct-sum homology decomposition
     `HyperbolicSurfaceLoopHomology g ConjNonTriv k = H_k(N; ℤ) ⊕ ⨁_{[g]≠[e]} H_k(S¹; ℤ)`,
     vanishing in degrees `k > 2` (`subsingleton_hyperbolicSurfaceLoopHomology_of_two_lt`) and
     having `H₂(ℒN; ℤ) ≅ ℤ` spanned by the unit class `loopHomologyUnit`
     (`eq_smul_loopHomologyUnit`).
   - For any `ℤ`-bilinear graded loop product `star : H_i × H_j → H_{i+j-2}` with unit
     `loopHomologyUnit`, any factorization `x ⋆ y = 1` forces `i = 2`, `j = 2`, `x = ±1`, and
     `y = ±1` (`hyperbolic_surface_loop_product_no_nontrivial_unit_factorization`).
4. **Contractible almost-existence in cotangent bundles (`Oancea.tex`, lines 14, 29)**:
   - Statement of the Barraud–Damian–Humilière–Oancea conjecture for closed non-`K(π, 1)`
     manifolds (`¬ TauCeti.IsAspherical M x`) and closed connected regular hypersurfaces
     (`ContractibleAlmostExistenceConjecture`).
   - Finiteness of `c^0_HZ(D*M)` implies contractible almost-existence in `D*_R M` and in `T*M`
     on every nonempty regular level whose sublevel sets just above `c` are compact and contained
     in `D*_R M` (`hasContractibleAlmostExistence_codiscBundle_of_contractibleHZCapacity_ne_top`,
     `hasContractibleAlmostExistence_codiscBundleOfRadius_of_contractibleHZCapacity_ne_top`).

## Main declarations

- `Papers.arxiv_2602_12896.codiscBundleOfRadius`,
  `Papers.arxiv_2602_12896.codiscBundleOfRadius_one_eq`,
  `Papers.arxiv_2602_12896.fiberScale`,
  `Papers.arxiv_2602_12896.image_fiberScale_codiscBundle`,
  `Papers.arxiv_2602_12896.contMDiff_fiberScale`,
  `Papers.arxiv_2602_12896.mpullback_fiberScale_liouvilleForm`,
  `Papers.arxiv_2602_12896.mpullback_fiberScale_symplecticForm`,
  `Papers.arxiv_2602_12896.fiberScaleDiffeomorph`,
  `Papers.arxiv_2602_12896.contractibleHZCapacity_codiscBundleOfRadius`.
- `Papers.arxiv_2602_12896.orientableSurfaceEulerChar`,
  `Papers.arxiv_2602_12896.lagrangianSurfaceSelfIntersection`,
  `Papers.arxiv_2602_12896.hodgeIndexIntersectionForm`,
  `Papers.arxiv_2602_12896.kahlerIntersectionClass`,
  `Papers.arxiv_2602_12896.hodgeIndexIntersectionForm_nonpos_of_orthogonal`,
  `Papers.arxiv_2602_12896.lagrangian_surface_ruled_embedding_obstruction`.
- `Papers.arxiv_2602_12896.ClosedOrientableSurfaceHomology`,
  `Papers.arxiv_2602_12896.CircleHomology`,
  `Papers.arxiv_2602_12896.HyperbolicSurfaceLoopHomology`,
  `Papers.arxiv_2602_12896.loopHomologyUnit`,
  `Papers.arxiv_2602_12896.subsingleton_hyperbolicSurfaceLoopHomology_of_two_lt`,
  `Papers.arxiv_2602_12896.eq_smul_loopHomologyUnit`,
  `Papers.arxiv_2602_12896.hyperbolic_surface_loop_product_no_nontrivial_unit_factorization`.
- `ContractibleAlmostExistenceConjecture`,
  `hasContractibleAlmostExistence_codiscBundle_of_contractibleHZCapacity_ne_top`,
  `hasContractibleAlmostExistence_codiscBundleOfRadius_of_contractibleHZCapacity_ne_top`.

## Source correspondence

- `Contributions/Bimmermann.tex` (lines 14–33, 87–121).
- `Contributions/Oancea.tex` (lines 14, 29).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle Set TauCeti TauCeti.CotangentBundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace Papers.arxiv_2602_12896

/-! ### Disk cotangent bundle scaling (`Bimmermann.tex`, lines 24–33) -/

section DiskCotangentBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E H₀)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H₀ M]

/-- Radius-`R` disk cotangent bundle `D*_R M = { z ∈ T*M | ‖z.2‖ ≤ R }` (`Bimmermann.tex`,
line 25). -/
def codiscBundleOfRadius [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (R : ℝ) :
    Set (CotangentBundle I M) :=
  { z | ‖z.2‖ ≤ R }

/-- Membership characterization for `codiscBundleOfRadius`. -/
@[simp]
theorem mem_codiscBundleOfRadius [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : ℝ} {z : CotangentBundle I M} :
    z ∈ codiscBundleOfRadius I M R ↔ ‖z.2‖ ≤ R :=
  Iff.rfl

/-- At `R = 1`, `codiscBundleOfRadius I M 1` equals `TauCeti.CotangentBundle.codiscBundle`. -/
theorem codiscBundleOfRadius_one_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    codiscBundleOfRadius I M 1 = codiscBundle I M := by
  ext z
  simp [mem_codiscBundle]

/-- Fiberwise scaling `(q, p) ↦ (q, R • p)` on the cotangent bundle `T*M` (`Bimmermann.tex`,
line 27). -/
def fiberScale (R : ℝ) (z : CotangentBundle I M) : CotangentBundle I M :=
  ⟨z.proj, R • z.2⟩

@[simp]
theorem fiberScale_proj (R : ℝ) (z : CotangentBundle I M) :
    (fiberScale I M R z).proj = z.proj :=
  rfl

@[simp]
theorem fiberScale_snd (R : ℝ) (z : CotangentBundle I M) :
    (fiberScale I M R z).2 = R • z.2 :=
  rfl

/-- For `R > 0`, fiberwise dilation by `R` maps the unit disk cotangent bundle `D*_1 M` onto
`D*_R M`. -/
theorem image_fiberScale_codiscBundle [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : ℝ} (hR : 0 < R) :
    fiberScale I M R '' codiscBundle I M = codiscBundleOfRadius I M R := by
  ext z
  simp only [mem_image, mem_codiscBundle, mem_codiscBundleOfRadius]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change ‖R • w.2‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  · intro hz
    refine ⟨⟨z.proj, R⁻¹ • z.2⟩, ?_, ?_⟩
    · simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      rw [inv_mul_le_iff₀ hR]
      linarith
    · refine TotalSpace.ext rfl (heq_of_eq ?_)
      change R • (R⁻¹ • z.2) = z.2
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

end DiskCotangentBasic

section DiskCotangentScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E H₀)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]

/-- Smoothness of `fiberScale I M R` on `T*M`. -/
theorem contMDiff_fiberScale (R : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fiberScale I M R) := by
  intro z₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨(Bundle.contMDiff_proj _ z₀), ?_⟩
  have htriv : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun z : CotangentBundle I M ↦
        (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj z).2) z₀ :=
    (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2
  have hsmul : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun z : CotangentBundle I M ↦
        R • (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj z).2) z₀ :=
    (contMDiffAt_const (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I' := 𝓘(ℝ)) (c := R)).smul htriv
  refine hsmul.congr_of_eventuallyEq ?_
  let e := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj
  filter_upwards [e.open_baseSet.preimage
      (Bundle.contMDiff_proj (n := ∞) (IB := I)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).continuous |>.mem_nhds
      (mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj)] with z hz
  change (e ⟨z.proj, R • z.2⟩).2 = R • (e z).2
  rw [← e.linearEquivAt_apply (R := ℝ) z.proj hz, map_smul, e.linearEquivAt_apply (R := ℝ)]

/-- **Pullback of the Liouville form under fiberwise dilation**:
`Φ_R^* λ = R • λ` (`Bimmermann.tex`, lines 28–30). -/
theorem mpullback_fiberScale_liouvilleForm (R : ℝ) :
    SmoothForm.mpullback (fiberScale I M R) (contMDiff_fiberScale I M R) (liouvilleForm I M) =
      R • liouvilleForm I M := by
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun f ↦ f v) (mpullback_liouvilleForm_apply_of_eq_smul
    (contMDiff_fiberScale I M R) contMDiff_id (fun _ ↦ R) (fun _ ↦ rfl) z)
  rw [SmoothForm.mpullback_id] at h
  exact h

/-- **Pullback of the canonical symplectic form under fiberwise dilation**:
`Φ_R^* (dλ) = R • dλ` (`Bimmermann.tex`, lines 28–30). -/
theorem mpullback_fiberScale_symplecticForm (R : ℝ) :
    SmoothForm.mpullback (fiberScale I M R) (contMDiff_fiberScale I M R) (symplecticForm I M) =
      R • symplecticForm I M := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_fiberScale_liouvilleForm, map_smul, smul_neg]

/-- Fiberwise scaling by `R > 0` as a smooth diffeomorphism `T*M ≃ₘ T*M`. -/
def fiberScaleDiffeomorph {R : ℝ} (hR : 0 < R) :
    CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
      CotangentBundle I M where
  toFun := fiberScale I M R
  invFun := fiberScale I M R⁻¹
  left_inv z := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    change R⁻¹ • (R • z.2) = z.2
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  right_inv z := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    change R • (R⁻¹ • z.2) = z.2
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  contMDiff_toFun := contMDiff_fiberScale I M R
  contMDiff_invFun := contMDiff_fiberScale I M R⁻¹

/-- **Capacity scaling for disk cotangent bundles (`Bimmermann.tex`, lines 28–33)**:
for any `R > 0`, `c^0_HZ(D*_R M, ω_can) = R * c^0_HZ(D*_1 M, ω_can)`. -/
theorem contractibleHZCapacity_codiscBundleOfRadius [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : ℝ} (hR : 0 < R) :
    (symplecticForm I M).contractibleHZCapacity (codiscBundleOfRadius I M R) =
      ENNReal.ofReal R * (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) := by
  have hsymp : (symplecticForm I M).IsSymplectic :=
    isSymplectic_symplecticForm (I := I) (M := M)
  rw [← image_fiberScale_codiscBundle I M hR]
  have himg := hsymp.isNondegenerate.contractibleHZCapacity_image
    (fiberScaleDiffeomorph I M hR) (mpullback_fiberScale_symplecticForm I M R) (codiscBundle I M)
  change (symplecticForm I M).contractibleHZCapacity
    (fiberScale I M R '' codiscBundle I M) = _ at himg
  rw [himg, hsymp.isNondegenerate.contractibleHZCapacity_smul hR (codiscBundle I M)]

end DiskCotangentScaling

/-! ### Ruled-surface Hodge-index Lagrangian obstruction (`Bimmermann.tex`, lines 87–95) -/

/-- Euler characteristic `χ(N) = 2 - 2 g` of a closed orientable surface `N` of genus `g`. -/
def orientableSurfaceEulerChar (g : ℕ) : ℤ :=
  2 - 2 * (g : ℤ)

/-- Self-intersection `[N]² = -χ(N) = 2 g - 2` of a closed orientable Lagrangian surface `N` of
genus `g` in a complex surface (`Bimmermann.tex`, line 89). -/
def lagrangianSurfaceSelfIntersection (g : ℕ) : ℝ :=
  -(orientableSurfaceEulerChar g : ℝ)

/-- Canonical Hodge-index intersection pairing of signature `(1, b⁻)` on `H²(Σ; ℝ) ≃ ℝ × W`
of a ruled complex surface `Σ` (`Bimmermann.tex`, line 95), with `Q((t₁, w₁), (t₂, w₂)) =
c t₁ t₂ - ⟪w₁, w₂⟫` where `c = [ω]² > 0`. -/
def hodgeIndexIntersectionForm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (c : ℝ) : LinearMap.BilinForm ℝ (ℝ × W) :=
  LinearMap.mk₂ ℝ (fun x y : ℝ × W ↦ c * x.1 * y.1 - inner ℝ x.2 y.2)
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left,
        starRingEnd_apply, star_trivial]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]
      ring)

/-- Kähler cohomology direction `[ω] = (1, 0) ∈ ℝ × W` in the `(1, b⁻)` Hodge-index splitting. -/
def kahlerIntersectionClass (W : Type*) [Zero W] : ℝ × W :=
  (1, 0)

/-- **Hodge index negativity on the primitive subspace (`Bimmermann.tex`, line 95)**:
in signature `(1, b⁻)` (`c ≠ 0`), any class `y ∈ H²(Σ; ℝ)` orthogonal to the Kähler class `[ω]`
satisfies `y · y ≤ 0`. -/
theorem hodgeIndexIntersectionForm_nonpos_of_orthogonal {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c : ℝ} (hc : c ≠ 0) {y : ℝ × W}
    (horth : hodgeIndexIntersectionForm c (kahlerIntersectionClass W) y = 0) :
    hodgeIndexIntersectionForm c y y ≤ 0 := by
  dsimp only [hodgeIndexIntersectionForm, kahlerIntersectionClass, LinearMap.mk₂_apply] at horth ⊢
  simp only [inner_zero_left, sub_zero, mul_one] at horth
  have hy1 : y.1 = 0 := (mul_eq_zero.1 horth).resolve_left hc
  rw [hy1]
  simp only [mul_zero, zero_sub, real_inner_self_eq_norm_sq]
  exact neg_nonpos.2 (sq_nonneg _)

/-- **Lagrangian embedding obstruction for orientable hyperbolic surfaces (`Bimmermann.tex`,
lines 87–95)**: for a closed orientable surface of genus `g ≥ 2`, the self-intersection
`[N]² = -χ(N) = 2 g - 2` is strictly positive, so no class `u ∈ H²(Σ; ℝ)` representing `[N]`
can satisfy the Lagrangian orthogonality condition `[ω] · u = 0` in a ruled complex surface. -/
theorem lagrangian_surface_ruled_embedding_obstruction {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c : ℝ} (hc : c ≠ 0) {g : ℕ} (hg : 2 ≤ g) {u : ℝ × W}
    (hself : hodgeIndexIntersectionForm c u u = lagrangianSurfaceSelfIntersection g) :
    hodgeIndexIntersectionForm c (kahlerIntersectionClass W) u ≠ 0 := by
  intro horth
  have hnonpos := hodgeIndexIntersectionForm_nonpos_of_orthogonal hc horth
  rw [hself, lagrangianSurfaceSelfIntersection, orientableSurfaceEulerChar] at hnonpos
  push_cast at hnonpos
  have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  linarith

/-! ### Free loop space homology & pair-of-pants product obstruction
(`Bimmermann.tex`, lines 104–121) -/

/-- Integral homology `H_k(N; ℤ)` of a closed orientable surface `N` of genus `g`:
`H₀ ≅ ℤ`, `H₁ ≅ ℤ^{2g}`, `H₂ ≅ ℤ`, and `H_k = 0` for `k ≥ 3`. -/
def ClosedOrientableSurfaceHomology (g : ℕ) : ℕ → Type
  | 0 => ℤ
  | 1 => Fin (2 * g) → ℤ
  | 2 => ℤ
  | _ + 3 => PUnit

instance (g k : ℕ) : AddCommGroup (ClosedOrientableSurfaceHomology g k) :=
  match k with
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup (Fin (2 * g) → ℤ))
  | 2 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit)

instance (g k : ℕ) : Module ℤ (ClosedOrientableSurfaceHomology g k) :=
  match k with
  | 0 => inferInstanceAs (Module ℤ ℤ)
  | 1 => inferInstanceAs (Module ℤ (Fin (2 * g) → ℤ))
  | 2 => inferInstanceAs (Module ℤ ℤ)
  | _ + 3 => inferInstanceAs (Module ℤ PUnit)

/-- Integral homology `H_k(S¹; ℤ)` of the circle: `H₀ ≅ ℤ`, `H₁ ≅ ℤ`, and `H_k = 0` for `k ≥ 2`. -/
def CircleHomology : ℕ → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => PUnit

instance (k : ℕ) : AddCommGroup (CircleHomology k) :=
  match k with
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

instance (k : ℕ) : Module ℤ (CircleHomology k) :=
  match k with
  | 0 => inferInstanceAs (Module ℤ ℤ)
  | 1 => inferInstanceAs (Module ℤ ℤ)
  | _ + 2 => inferInstanceAs (Module ℤ PUnit)

/-- **Free loop space homology of a closed hyperbolic surface (`Bimmermann.tex`, lines 114–119)**:
`H_k(ℒN; ℤ) ≅ H_k(N; ℤ) ⊕ ⨁_{[g] ≠ [e]} H_k(S¹; ℤ)` indexed by nontrivial conjugacy classes
`ConjNonTriv` of `π₁(N)`. -/
def HyperbolicSurfaceLoopHomology (g : ℕ) (ConjNonTriv : Type*) (k : ℕ) : Type _ :=
  ClosedOrientableSurfaceHomology g k × (ConjNonTriv →₀ CircleHomology k)

instance (g : ℕ) (ConjNonTriv : Type*) (k : ℕ) :
    AddCommGroup (HyperbolicSurfaceLoopHomology g ConjNonTriv k) :=
  inferInstanceAs (AddCommGroup (ClosedOrientableSurfaceHomology g k ×
    (ConjNonTriv →₀ CircleHomology k)))

instance (g : ℕ) (ConjNonTriv : Type*) (k : ℕ) :
    Module ℤ (HyperbolicSurfaceLoopHomology g ConjNonTriv k) :=
  inferInstanceAs (Module ℤ (ClosedOrientableSurfaceHomology g k ×
    (ConjNonTriv →₀ CircleHomology k)))

/-- The fundamental / unit class `1 ∈ H₂(ℒN; ℤ)` corresponding to the generator of
`H₂(N; ℤ) ≅ ℤ`. -/
def loopHomologyUnit (g : ℕ) (ConjNonTriv : Type*) :
    HyperbolicSurfaceLoopHomology g ConjNonTriv 2 :=
  ((1 : ℤ), 0)

/-- `H_k(ℒN; ℤ) = 0` for all degrees `k > 2`. -/
theorem subsingleton_hyperbolicSurfaceLoopHomology_of_two_lt (g : ℕ) (ConjNonTriv : Type*)
    {k : ℕ} (hk : 2 < k) :
    Subsingleton (HyperbolicSurfaceLoopHomology g ConjNonTriv k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  change Subsingleton (PUnit × (ConjNonTriv →₀ PUnit))
  infer_instance

/-- **Rank-1 degree-2 structure (`Bimmermann.tex`, line 121)**:
`H₂(ℒN; ℤ) ≅ ℤ` is generated by the unit class `loopHomologyUnit`. -/
theorem eq_smul_loopHomologyUnit (g : ℕ) (ConjNonTriv : Type*)
    (x : HyperbolicSurfaceLoopHomology g ConjNonTriv 2) :
    ∃ a : ℤ, x = a • loopHomologyUnit g ConjNonTriv := by
  rcases x with ⟨a, f⟩
  refine ⟨a, ?_⟩
  have : Subsingleton (CircleHomology 2) := inferInstanceAs (Subsingleton PUnit)
  have hf : f = 0 := Subsingleton.elim f 0
  rw [hf]
  let k : ℤ := a
  change ((k, (0 : ConjNonTriv →₀ PUnit)) : ℤ × (ConjNonTriv →₀ PUnit)) =
    k • ((1 : ℤ), (0 : ConjNonTriv →₀ PUnit))
  rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]

/-- **Obstruction to nontrivial pair-of-pants products `x ⋆ y = 1` (`Bimmermann.tex`, line 121)**:
for any `ℤ`-bilinear graded loop product
`star : (i j : ℕ) → H_i(ℒN; ℤ) →ₗ[ℤ] H_j(ℒN; ℤ) →ₗ[ℤ] H_{i+j-2}(ℒN; ℤ)` having
`loopHomologyUnit` as unit (`1 ⋆ 1 = 1`), any factorization `x ⋆ y = 1` forces `i = 2`, `j = 2`,
`x = ±1`, and `y = ±1` (no nontrivial factorization exists). -/
theorem hyperbolic_surface_loop_product_no_nontrivial_unit_factorization
    (g : ℕ) (ConjNonTriv : Type*)
    (star : (i j : ℕ) → HyperbolicSurfaceLoopHomology g ConjNonTriv i →ₗ[ℤ]
      HyperbolicSurfaceLoopHomology g ConjNonTriv j →ₗ[ℤ]
      HyperbolicSurfaceLoopHomology g ConjNonTriv (i + j - 2))
    (hunit : star 2 2 (loopHomologyUnit g ConjNonTriv) (loopHomologyUnit g ConjNonTriv) =
      loopHomologyUnit g ConjNonTriv)
    {i j : ℕ} {x : HyperbolicSurfaceLoopHomology g ConjNonTriv i}
    {y : HyperbolicSurfaceLoopHomology g ConjNonTriv j}
    (hprod : i + j - 2 = 2)
    (heq : hprod ▸ star i j x y = loopHomologyUnit g ConjNonTriv) :
    ∃ (hi : i = 2) (hj : j = 2),
      (hi ▸ x = loopHomologyUnit g ConjNonTriv ∨ hi ▸ x = -loopHomologyUnit g ConjNonTriv) ∧
      (hj ▸ y = loopHomologyUnit g ConjNonTriv ∨ hj ▸ y = -loopHomologyUnit g ConjNonTriv) := by
  have h1_ne : loopHomologyUnit g ConjNonTriv ≠ 0 := by
    intro h0
    have h10 : (1 : ℤ) = 0 := congrArg Prod.fst h0
    omega
  have hcast_zero : ∀ {a b : ℕ} (hab : a = b),
      hab ▸ (0 : HyperbolicSurfaceLoopHomology g ConjNonTriv a) = 0 := by
    rintro a b rfl
    rfl
  have hi : i ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hx0 : x = 0 :=
      (subsingleton_hyperbolicSurfaceLoopHomology_of_two_lt g ConjNonTriv hgt).elim x 0
    apply h1_ne
    rw [← heq, hx0, map_zero, LinearMap.zero_apply, hcast_zero hprod]
  have hj : j ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hy0 : y = 0 :=
      (subsingleton_hyperbolicSurfaceLoopHomology_of_two_lt g ConjNonTriv hgt).elim y 0
    apply h1_ne
    rw [← heq, hy0, map_zero, hcast_zero hprod]
  have hi2 : i = 2 := by omega
  have hj2 : j = 2 := by omega
  subst hi2
  subst hj2
  change star 2 2 x y = loopHomologyUnit g ConjNonTriv at heq
  obtain ⟨a, rfl⟩ := eq_smul_loopHomologyUnit g ConjNonTriv x
  obtain ⟨b, rfl⟩ := eq_smul_loopHomologyUnit g ConjNonTriv y
  simp only [map_smul, LinearMap.smul_apply, hunit, smul_smul] at heq
  have hab : b * a = 1 := by
    have hfst := congrArg Prod.fst heq
    change (b * a) * (1 : ℤ) = (1 : ℤ) at hfst
    linarith
  have hb_unit : b = 1 ∨ b = -1 :=
    Int.mul_eq_one_iff_eq_one_or_neg_one.1 hab |>.imp And.left And.left
  have ha_unit : a = 1 ∨ a = -1 :=
    Int.mul_eq_one_iff_eq_one_or_neg_one.1 hab |>.imp And.right And.right
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rcases ha_unit with rfl | rfl
    · left; exact one_smul ℤ _
    · right; exact neg_one_smul ℤ _
  · rcases hb_unit with rfl | rfl
    · left; exact one_smul ℤ _
    · right; exact neg_one_smul ℤ _

/-! ### Contractible almost-existence in cotangent bundles (`Oancea.tex`, lines 14, 29) -/

/-- **Barraud–Damian–Humilière–Oancea Conjecture (`Oancea.tex`, line 14)**:
for a closed manifold `M` (`[I.Boundaryless]`, `[CompactSpace M]`) that is not a `K(π, 1)` space
(`∀ x : M, ¬ TauCeti.IsAspherical M x`), every closed and connected regular energy level
`H⁻¹(c)` of a proper smooth Hamiltonian `H : T*M → ℝ` has the contractible almost-existence
property on some open neighborhood `(c - ε, c + ε)` of `c`. -/
def ContractibleAlmostExistenceConjecture
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀]
    (I : ModelWithCorners ℝ E H₀)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] : Prop :=
  I.Boundaryless →
  CompactSpace M →
  (∀ x : M, ¬ TauCeti.IsAspherical M x) →
  ∀ (H : CotangentBundle I M → ℝ),
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H →
    (∀ K : Set ℝ, IsCompact K → IsCompact (H ⁻¹' K)) →
    ∀ c : ℝ, IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) H c →
    IsCompact (H ⁻¹' {c}) →
    ConnectedSpace (H ⁻¹' {c}) →
    ∃ ε > 0, ∀ c' ∈ Ioo (c - ε) (c + ε),
      IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) H c' →
      (symplecticForm I M).HasContractibleAlmostExistence Set.univ H c'

section OanceaAlmostExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]
  [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Contractible almost-existence from finiteness of `c^0_HZ(D*M)` (`Oancea.tex`, line 29)**:
on a boundaryless Hausdorff smooth Riemannian manifold `M`, finiteness of the `π₁`-sensitive
Hofer–Zehnder capacity `c^0_HZ(D*M)` implies the contractible almost-existence property in `D*M`
on every nonempty regular level `H⁻¹(c)` of a smooth Hamiltonian whose sublevel sets just above `c`
are compact and contained in `D*M`. -/
theorem hasContractibleAlmostExistence_codiscBundle_of_contractibleHZCapacity_ne_top
    (hcap : (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) ≠ ⊤)
    {H : CotangentBundle I M → ℝ}
    (hH : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H)
    {c : ℝ} (hreg : IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) H c)
    (hne : (H ⁻¹' {c}).Nonempty)
    (hb : ∃ b > c, IsCompact {z | H z ≤ b} ∧ {z | H z < b} ⊆ codiscBundle I M) :
    (symplecticForm I M).HasContractibleAlmostExistence (codiscBundle I M) H c := by
  obtain ⟨b, hcb, hcpt, hW⟩ := hb
  exact (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
    |>.hasContractibleAlmostExistence_of_contractibleHZCapacity_ne_top
    hH hcap hcb hcpt hW hreg hne

/-- **Contractible almost-existence in `D*_R M` (`Bimmermann.tex`, line 31 +
`Oancea.tex`, line 29)**: by capacity scaling `c^0_HZ(D*_R M) = R * c^0_HZ(D*_1 M)`, finiteness
of `c^0_HZ(D*M)` implies contractible almost-existence in `D*_R M` for every radius `R > 0`. -/
theorem hasContractibleAlmostExistence_codiscBundleOfRadius_of_contractibleHZCapacity_ne_top
    (hcap : (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    {H : CotangentBundle I M → ℝ}
    (hH : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H)
    {c : ℝ} (hreg : IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) H c)
    (hne : (H ⁻¹' {c}).Nonempty)
    (hb : ∃ b > c, IsCompact {z | H z ≤ b} ∧
      {z | H z < b} ⊆ codiscBundleOfRadius I M R) :
    (symplecticForm I M).HasContractibleAlmostExistence (codiscBundleOfRadius I M R) H c := by
  have hcapR :
      (symplecticForm I M).contractibleHZCapacity (codiscBundleOfRadius I M R) ≠ ⊤ := by
    rw [contractibleHZCapacity_codiscBundleOfRadius I M hR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcap
  obtain ⟨b, hcb, hcpt, hW⟩ := hb
  exact (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
    |>.hasContractibleAlmostExistence_of_contractibleHZCapacity_ne_top
    hH hcapR hcb hcpt hW hreg hne

end OanceaAlmostExistence

end Papers.arxiv_2602_12896
