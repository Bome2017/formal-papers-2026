module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Papers.arxiv_2610_34355.DiscCalculus

/-!
# Complex Geodesics, Holomorphic Left Inverses, and Lempert Left Inverses

Foundational definitions and general results for complex geodesics and Lempert left inverses on
domains `D ⊆ E` in complex normed spaces, formalizing Section 1 of Naveen Gupta, *Lempert left
inverses of the Royal and Flat geodesics of the symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.IsHolomorphicDisc`,
  `Papers.arxiv_2610_34355.IsHolomorphicToDisc`: holomorphic discs into `D ⊆ E` and
  holomorphic maps `D → 𝔻`.
* `Papers.arxiv_2610_34355.IsComplexHyperplane`,
  `Papers.arxiv_2610_34355.IsHolomorphicLeftInverse`,
  `Papers.arxiv_2610_34355.IsComplexGeodesic`,
  `Papers.arxiv_2610_34355.caratheodoryDistOn_complexGeodesic`: affine complex hyperplanes,
  holomorphic left inverses, complex geodesics, and Carathéodory-distance isometry.
* `Papers.arxiv_2610_34355.IsLempertLeftInverse`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_iff_fibre_eq_ker`,
  `Papers.arxiv_2610_34355.lempertLeftInverses`,
  `Papers.arxiv_2610_34355.lempertLeftInversesContinuous`,
  `Papers.arxiv_2610_34355.isPathConnected_lempertLeftInverses_of_compactOpen`: Lempert left
  inverses, their tangent-kernel characterization on open domains, and compact-open to pointwise
  path-connectedness transfer.
* `Papers.arxiv_2610_34355.unitBallCoordDisc`, `Papers.arxiv_2610_34355.unitBallFstProj`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_unitBallCoordDisc`,
  `Papers.arxiv_2610_34355.isComplexGeodesic_unitBallCoordDisc`: benchmark check on the 2D unit
  ball.

## Source correspondence

* Section 1 (`arXiv:2610.34355v1`, lines 63–92): complex geodesics, holomorphic left inverses,
  Lempert left inverses, and collections of Lempert left inverses (`IsHolomorphicLeftInverse`,
  `IsComplexGeodesic`, `IsComplexHyperplane`, `IsLempertLeftInverse`,
  `isLempertLeftInverse_iff_fibre_eq_ker`, `lempertLeftInverses`, `lempertLeftInversesContinuous`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

section DiscMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `f : 𝔻 → D` into `D ⊆ E` is a holomorphic disc if its ambient inclusion `z ↦ (f z : E)`
is holomorphic on `𝔻`. -/
def IsHolomorphicDisc {D : Set E} (f : 𝔻 → D) : Prop :=
  Disc.IsHolomorphic (fun z : 𝔻 ↦ (f z : E))

/-- Definitional unfolding of `IsHolomorphicDisc`. -/
theorem isHolomorphicDisc_def {D : Set E} (f : 𝔻 → D) :
    IsHolomorphicDisc f = Disc.IsHolomorphic (fun z : 𝔻 ↦ (f z : E)) := by rfl

@[grind =] theorem isHolomorphicDisc_iff {D : Set E} {f : 𝔻 → D} :
    IsHolomorphicDisc f ↔ Disc.IsHolomorphic (fun z : 𝔻 ↦ (f z : E)) := by exact Iff.rfl

/-- Every holomorphic disc `f : 𝔻 → D` is continuous. -/
theorem IsHolomorphicDisc.continuous {D : Set E} {f : 𝔻 → D} (hf : IsHolomorphicDisc f) :
    Continuous f := by
  rw [isHolomorphicDisc_def] at hf
  exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr (Disc.IsHolomorphic.continuous hf)

/-- A map `G : D → 𝔻` from `D ⊆ E` into the open unit disc is holomorphic if its scalar inclusion
`q ↦ (G q : ℂ)` is holomorphic on `D`. -/
def IsHolomorphicToDisc {D : Set E} (G : D → 𝔻) : Prop :=
  IsHolomorphicOnDomain (fun q : D ↦ (G q : ℂ))

/-- Definitional unfolding of `IsHolomorphicToDisc`. -/
theorem isHolomorphicToDisc_def {D : Set E} (G : D → 𝔻) :
    IsHolomorphicToDisc G = IsHolomorphicOnDomain (fun q : D ↦ (G q : ℂ)) := by rfl

@[grind =] theorem isHolomorphicToDisc_iff {D : Set E} {G : D → 𝔻} :
    IsHolomorphicToDisc G ↔ IsHolomorphicOnDomain (fun q : D ↦ (G q : ℂ)) := by exact Iff.rfl

/-- Every holomorphic map `G : D → 𝔻` is continuous. -/
theorem IsHolomorphicToDisc.continuous {D : Set E} {G : D → 𝔻} (hG : IsHolomorphicToDisc G) :
    Continuous G := by
  rw [isHolomorphicToDisc_def] at hG
  exact UnitDisc.isEmbedding_coe.continuous_iff.mpr (IsHolomorphicOnDomain.continuous hG)

/-- Composing `G : D → 𝔻` (`IsHolomorphicToDisc G`) with `f : 𝔻 → D` (`IsHolomorphicDisc f`)
produces a holomorphic map `z ↦ (G (f z) : ℂ)` on `𝔻`. -/
theorem IsHolomorphicToDisc.comp_disc {D : Set E} {G : D → 𝔻} (hG : IsHolomorphicToDisc G)
    {f : 𝔻 → D} (hf : IsHolomorphicDisc f) :
    Disc.IsHolomorphic (fun z : 𝔻 ↦ (G (f z) : ℂ)) := by
  rw [isHolomorphicToDisc_def] at hG
  rw [isHolomorphicDisc_def] at hf
  exact IsHolomorphicOnDomain.comp_unitDisc hG hf

end DiscMaps

section LempertLeftInverses

/-- An affine complex hyperplane in a `ℂ`-module `E` is a level set `{x : E | L x = c}` of a
nonzero `ℂ`-linear functional `L : E →ₗ[ℂ] ℂ`. -/
def IsComplexHyperplane {E : Type*} [AddCommGroup E] [Module ℂ E] (H : Set E) : Prop :=
  ∃ (L : E →ₗ[ℂ] ℂ) (c : ℂ), L ≠ 0 ∧ H = {x : E | L x = c}

/-- Definitional unfolding of `IsComplexHyperplane`. -/
theorem isComplexHyperplane_def {E : Type*} [AddCommGroup E] [Module ℂ E] (H : Set E) :
    IsComplexHyperplane H =
      (∃ (L : E →ₗ[ℂ] ℂ) (c : ℂ), L ≠ 0 ∧ H = {x : E | L x = c}) := by rfl

@[grind =] theorem isComplexHyperplane_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    {H : Set E} :
    IsComplexHyperplane H ↔ ∃ (L : E →ₗ[ℂ] ℂ) (c : ℂ), L ≠ 0 ∧ H = {x : E | L x = c} := by
  exact Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `G : D → 𝔻` is a holomorphic left inverse to a map `f : 𝔻 → D` if `G` is holomorphic and
`G (f z) = z` for all `z : 𝔻`. -/
def IsHolomorphicLeftInverse {D : Set E} (f : 𝔻 → D) (G : D → 𝔻) : Prop :=
  IsHolomorphicToDisc G ∧ ∀ z : 𝔻, G (f z) = z

/-- Definitional unfolding of `IsHolomorphicLeftInverse`. -/
theorem isHolomorphicLeftInverse_def {D : Set E} (f : 𝔻 → D) (G : D → 𝔻) :
    IsHolomorphicLeftInverse f G = (IsHolomorphicToDisc G ∧ ∀ z : 𝔻, G (f z) = z) := by rfl

@[grind =] theorem isHolomorphicLeftInverse_iff {D : Set E} {f : 𝔻 → D} {G : D → 𝔻} :
    IsHolomorphicLeftInverse f G ↔ IsHolomorphicToDisc G ∧ ∀ z : 𝔻, G (f z) = z := by
  exact Iff.rfl

/-- Underlying holomorphicity of a holomorphic left inverse. -/
theorem IsHolomorphicLeftInverse.isHolomorphicToDisc {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsHolomorphicLeftInverse f G) : IsHolomorphicToDisc G :=
  (isHolomorphicLeftInverse_iff.mp hG).1

/-- Left-inverse evaluation identity `G (f z) = z`. -/
theorem IsHolomorphicLeftInverse.left_inv {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsHolomorphicLeftInverse f G) (z : 𝔻) : G (f z) = z :=
  (isHolomorphicLeftInverse_iff.mp hG).2 z

/-- Continuity of a holomorphic left inverse `G : D → 𝔻`. -/
theorem IsHolomorphicLeftInverse.continuous {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsHolomorphicLeftInverse f G) : Continuous G :=
  hG.isHolomorphicToDisc.continuous

/-- Differentiating `G (f z) = z` on an open set `D` yields
`domainFDeriv (fun q ↦ (G q : ℂ)) (f z) (Disc.cderiv (fun w ↦ (f w : E)) z) = 1`. -/
theorem domainFDeriv_comp_cderiv_eq_one {D : Set E} (hD : IsOpen D) {f : 𝔻 → D}
    (hf : IsHolomorphicDisc f) {G : D → 𝔻} (hG : IsHolomorphicLeftInverse f G) (z : 𝔻) :
    domainFDeriv (fun q : D ↦ (G q : ℂ)) (f z) (Disc.cderiv (fun w : 𝔻 ↦ (f w : E)) z) = 1 := by
  have hcomp := cderiv_comp_domain hD (isHolomorphicDisc_iff.mp hf)
    (isHolomorphicToDisc_iff.mp hG.isHolomorphicToDisc) z
  have hfun : ((fun q : D ↦ (G q : ℂ)) ∘ f) = fun w : 𝔻 ↦ (w : ℂ) := by
    ext w; simp [hG.left_inv w]
  rw [hfun, Disc.cderiv_coe] at hcomp
  exact hcomp.symm

/-- For a holomorphic left inverse `G` of a holomorphic disc `f` into an open set `D`, the Fréchet
derivative `domainFDeriv (fun q ↦ (G q : ℂ)) (f z)` is nonzero at every point `f z`. -/
theorem domainFDeriv_ne_zero_of_isHolomorphicLeftInverse {D : Set E} (hD : IsOpen D)
    {f : 𝔻 → D} (hf : IsHolomorphicDisc f) {G : D → 𝔻} (hG : IsHolomorphicLeftInverse f G)
    (z : 𝔻) : domainFDeriv (fun q : D ↦ (G q : ℂ)) (f z) ≠ 0 := by
  intro h0
  have h1 := domainFDeriv_comp_cderiv_eq_one hD hf hG z
  rw [h0, zero_apply] at h1
  exact zero_ne_one h1

/-- A map `f : 𝔻 → D` is a complex geodesic of `D ⊆ E` if it is a holomorphic disc admitting a
holomorphic left inverse `G : D → 𝔻`. -/
def IsComplexGeodesic {D : Set E} (f : 𝔻 → D) : Prop :=
  IsHolomorphicDisc f ∧ ∃ G : D → 𝔻, IsHolomorphicLeftInverse f G

/-- Definitional unfolding of `IsComplexGeodesic`. -/
theorem isComplexGeodesic_def {D : Set E} (f : 𝔻 → D) :
    IsComplexGeodesic f = (IsHolomorphicDisc f ∧ ∃ G : D → 𝔻, IsHolomorphicLeftInverse f G) := by
  rfl

@[grind =] theorem isComplexGeodesic_iff {D : Set E} {f : 𝔻 → D} :
    IsComplexGeodesic f ↔ IsHolomorphicDisc f ∧ ∃ G : D → 𝔻, IsHolomorphicLeftInverse f G := by
  exact Iff.rfl

/-- Every complex geodesic `f : 𝔻 → D` is an isometric embedding from the Poincaré/Möbius
pseudo-hyperbolic distance on `𝔻` to the Carathéodory pseudo-distance `caratheodoryDistOn D`. -/
theorem caratheodoryDistOn_complexGeodesic {D : Set E} {f : 𝔻 → D} (hf : IsComplexGeodesic f)
    (z w : 𝔻) :
    caratheodoryDistOn D (f z : E) (f w : E) = TauCeti.pseudoHyperbolicExpr (z : ℂ) (w : ℂ) := by
  rw [isComplexGeodesic_iff] at hf
  rcases hf with ⟨hfdisc, G, hG⟩
  rw [isHolomorphicDisc_iff, Disc.isHolomorphic_iff] at hfdisc
  rw [isHolomorphicLeftInverse_iff, isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff] at hG
  rcases hfdisc with ⟨Φ, hΦd, hΦ⟩
  rcases hG with ⟨⟨Ψ, hΨd, hΨ⟩, hGinv⟩
  have hΦmaps : MapsTo Φ (Metric.ball 0 1) D := fun u hu ↦ by
    have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have heq : Φ u = (f (.mk u hu') : E) := hΦ (.mk u hu')
    rw [heq]; exact (f (.mk u hu')).2
  have hΨmaps : MapsTo Ψ D (Metric.ball 0 1) := fun x hx ↦ by
    have heq : Ψ x = (G ⟨x, hx⟩ : ℂ) := hΨ ⟨x, hx⟩
    rw [heq]; exact mem_ball_zero_iff.mpr (G ⟨x, hx⟩).norm_lt_one
  have hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
  have hw : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr w.norm_lt_one
  refine le_antisymm ?_ ?_
  · have hle := caratheodoryDistOn_map_le hΦd hΦmaps hz hw
    have hfz : Φ (z : ℂ) = (f z : E) := hΦ z
    have hfw : Φ (w : ℂ) = (f w : E) := hΦ w
    rwa [hfz, hfw, caratheodoryDistOn_unitDisc hz hw] at hle
  · have hge := le_caratheodoryDistOn (f z).2 (f w).2 hΨd hΨmaps
    have hgz : Ψ (f z : E) = (z : ℂ) := (hΨ (f z)).trans (congrArg UnitDisc.coe (hGinv z))
    have hgw : Ψ (f w : E) = (w : ℂ) := (hΨ (f w)).trans (congrArg UnitDisc.coe (hGinv w))
    rwa [hgz, hgw] at hge

/-- A holomorphic left inverse `G : D → 𝔻` of `f : 𝔻 → D` is a Lempert left inverse (good left
inverse) if every fibre `G ⁻¹' {z}` is the intersection of `D` with an affine complex hyperplane
in `E`. -/
def IsLempertLeftInverse {D : Set E} (f : 𝔻 → D) (G : D → 𝔻) : Prop :=
  IsHolomorphicLeftInverse f G ∧
    ∀ z : 𝔻, ∃ H : Set E, IsComplexHyperplane H ∧ Subtype.val '' (G ⁻¹' {z}) = D ∩ H

/-- Definitional unfolding of `IsLempertLeftInverse`. -/
theorem isLempertLeftInverse_def {D : Set E} (f : 𝔻 → D) (G : D → 𝔻) :
    IsLempertLeftInverse f G =
      (IsHolomorphicLeftInverse f G ∧
        ∀ z : 𝔻, ∃ H : Set E, IsComplexHyperplane H ∧ Subtype.val '' (G ⁻¹' {z}) = D ∩ H) := by
  rfl

@[grind =] theorem isLempertLeftInverse_iff {D : Set E} {f : 𝔻 → D} {G : D → 𝔻} :
    IsLempertLeftInverse f G ↔
      IsHolomorphicLeftInverse f G ∧
        ∀ z : 𝔻, ∃ H : Set E, IsComplexHyperplane H ∧ Subtype.val '' (G ⁻¹' {z}) = D ∩ H := by
  exact Iff.rfl

/-- Every Lempert left inverse is a holomorphic left inverse. -/
theorem IsLempertLeftInverse.isHolomorphicLeftInverse {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsLempertLeftInverse f G) : IsHolomorphicLeftInverse f G :=
  (isLempertLeftInverse_iff.mp hG).1

/-- Underlying holomorphicity of a Lempert left inverse. -/
theorem IsLempertLeftInverse.isHolomorphicToDisc {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsLempertLeftInverse f G) : IsHolomorphicToDisc G :=
  hG.isHolomorphicLeftInverse.isHolomorphicToDisc

/-- Left-inverse evaluation `G (f z) = z` for a Lempert left inverse. -/
theorem IsLempertLeftInverse.left_inv {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsLempertLeftInverse f G) (z : 𝔻) : G (f z) = z :=
  hG.isHolomorphicLeftInverse.left_inv z

/-- Criterion constructing `IsLempertLeftInverse f G` from explicit nonzero `ℂ`-linear fibre
equations `G q = z ↔ L (q : E) = c`. -/
theorem IsLempertLeftInverse.of_fibre_linear {D : Set E} {f : 𝔻 → D} {G : D → 𝔻}
    (hG : IsHolomorphicLeftInverse f G)
    (hfib : ∀ z : 𝔻, ∃ (L : E →ₗ[ℂ] ℂ) (c : ℂ), L ≠ 0 ∧ ∀ q : D, G q = z ↔ L (q : E) = c) :
    IsLempertLeftInverse f G := by
  rw [isLempertLeftInverse_iff]
  refine ⟨hG, fun z ↦ ?_⟩
  rcases hfib z with ⟨L, c, hL, hiff⟩
  refine ⟨{x : E | L x = c}, isComplexHyperplane_iff.mpr ⟨L, c, hL, rfl⟩, Set.ext fun x ↦ ?_⟩
  exact ⟨fun ⟨q, hqz, hqx⟩ ↦ hqx ▸ ⟨q.2, (hiff q).mp hqz⟩,
    fun ⟨hxD, hLx⟩ ↦ ⟨⟨x, hxD⟩, (hiff ⟨x, hxD⟩).mpr hLx, rfl⟩⟩

/-- **Tangent-kernel characterization of Lempert left inverses**: on an open set `D ⊆ E`, a map
`G : D → 𝔻` is a Lempert left inverse to a holomorphic disc `f : 𝔻 → D` if and only if `G` is a
holomorphic left inverse and each fibre `{q ∈ D | G q = z}` equals
`{q ∈ D | domainFDeriv (G ·) (f z) (q - f z) = 0}`. -/
theorem isLempertLeftInverse_iff_fibre_eq_ker {D : Set E} (hD : IsOpen D) {f : 𝔻 → D}
    (hf : IsHolomorphicDisc f) (G : D → 𝔻) :
    IsLempertLeftInverse f G ↔
      IsHolomorphicLeftInverse f G ∧
        ∀ (z : 𝔻) (q : D),
          G q = z ↔ domainFDeriv (fun r : D ↦ (G r : ℂ)) (f z) ((q : E) - (f z : E)) = 0 := by
  constructor
  · intro hGL
    rcases isLempertLeftInverse_iff.mp hGL with ⟨hG, hfib⟩
    refine ⟨hG, fun z q ↦ ?_⟩
    rcases hfib z with ⟨H, hH_plane, hH⟩
    rw [isComplexHyperplane_iff] at hH_plane
    rcases hH_plane with ⟨L, c, -, rfl⟩
    have hq_iff : ∀ r : D, G r = z ↔ L (r : E) = c := fun r ↦ by
      have hmem : (r : E) ∈ Subtype.val '' (G ⁻¹' {z}) ↔ (r : E) ∈ D ∩ {x : E | L x = c} := by
        rw [hH]
      simpa [r.2] using hmem
    have hc : L (f z : E) = c := (hq_iff (f z)).mp (hG.left_inv z)
    have hq_sub : ∀ r : D, G r = z ↔ L ((r : E) - (f z : E)) = 0 := fun r ↦ by
      rw [hq_iff r, map_sub, hc, sub_eq_zero]
    set Λ : E →L[ℂ] ℂ := domainFDeriv (fun r : D ↦ (G r : ℂ)) (f z)
    have hker_sub : ∀ v : E, L v = 0 → Λ v = 0 := by
      classical
      intro v hv
      let γ : ℂ → E := fun t ↦ (f z : E) + t • v
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hγ0 : γ 0 ∈ D := by simp [γ]
      have hγ_deriv : HasDerivAt γ v 0 := by
        simpa only [γ, id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (f z : E)
      have hF : HasFDerivAt (fun x : E ↦ if hx : x ∈ D then (G ⟨x, hx⟩ : ℂ) else 0) Λ (γ 0) := by
        simpa [γ, Λ] using
          (isHolomorphicToDisc_iff.mp hG.isHolomorphicToDisc).hasFDerivAt_extend hD (f z)
      have hcomp_deriv : HasDerivAt
          ((fun x : E ↦ if hx : x ∈ D then (G ⟨x, hx⟩ : ℂ) else 0) ∘ γ) (Λ v) 0 :=
        hF.comp_hasDerivAt 0 hγ_deriv
      have hconst_ev : ((fun x : E ↦ if hx : x ∈ D then (G ⟨x, hx⟩ : ℂ) else 0) ∘ γ) =ᶠ[𝓝 0]
          fun _ : ℂ ↦ (z : ℂ) := by
        filter_upwards [(hD.preimage hγ_cont).mem_nhds hγ0] with t ht
        have htD : γ t ∈ D := ht
        have hGt : G ⟨γ t, htD⟩ = z := by rw [hq_sub ⟨γ t, htD⟩]; simp [γ, hv]
        simp [Function.comp_apply, htD, hGt]
      exact hcomp_deriv.unique ((hasDerivAt_const (0 : ℂ) (z : ℂ)).congr_of_eventuallyEq hconst_ev)
    set u₀ : E := Disc.cderiv (fun w : 𝔻 ↦ (f w : E)) z
    have hΛu₀ : Λ u₀ = 1 := domainFDeriv_comp_cderiv_eq_one hD hf hG z
    have hLu₀ : L u₀ ≠ 0 := fun h0 ↦ zero_ne_one ((hker_sub u₀ h0).symm.trans hΛu₀)
    have hL_eq : ∀ v : E, L v = L u₀ * Λ v := fun v ↦ by
      have hw : L (v - (L v / L u₀) • u₀) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLu₀, sub_self]
      have hΛw : Λ (v - (L v / L u₀) • u₀) = 0 := hker_sub _ hw
      rw [map_sub, map_smul, smul_eq_mul, hΛu₀, mul_one, sub_eq_zero] at hΛw
      rw [hΛw, mul_div_cancel₀ _ hLu₀]
    rw [hq_sub q, hL_eq ((q : E) - (f z : E)), mul_eq_zero, or_iff_right hLu₀]
  · rintro ⟨hG, hker⟩
    refine IsLempertLeftInverse.of_fibre_linear hG fun z ↦ ?_
    set Λ : E →L[ℂ] ℂ := domainFDeriv (fun r : D ↦ (G r : ℂ)) (f z)
    have hΛ_ne : Λ ≠ 0 := domainFDeriv_ne_zero_of_isHolomorphicLeftInverse hD hf hG z
    have hL_ne : (Λ : E →ₗ[ℂ] ℂ) ≠ 0 := fun h0 ↦ hΛ_ne (ContinuousLinearMap.coe_injective h0)
    refine ⟨(Λ : E →ₗ[ℂ] ℂ), Λ (f z : E), hL_ne, fun q ↦ ?_⟩
    rw [hker z q, map_sub, sub_eq_zero]; rfl

/-- The set of all Lempert left inverses `G : D → 𝔻` of `f : 𝔻 → D`. -/
def lempertLeftInverses {D : Set E} (f : 𝔻 → D) : Set (D → 𝔻) := {G | IsLempertLeftInverse f G}

/-- Definitional unfolding of `lempertLeftInverses`. -/
theorem lempertLeftInverses_def {D : Set E} (f : 𝔻 → D) :
    lempertLeftInverses f = {G | IsLempertLeftInverse f G} := by rfl

@[simp, grind =] theorem mem_lempertLeftInverses {D : Set E} {f : 𝔻 → D} {G : D → 𝔻} :
    G ∈ lempertLeftInverses f ↔ IsLempertLeftInverse f G := by exact Iff.rfl

/-- The set of all Lempert left inverses of `f : 𝔻 → D` bundled in `C(D, 𝔻)` with the
compact-open topology. -/
def lempertLeftInversesContinuous {D : Set E} (f : 𝔻 → D) : Set C(D, 𝔻) :=
  {G : C(D, 𝔻) | IsLempertLeftInverse f G}

/-- Definitional unfolding of `lempertLeftInversesContinuous`. -/
theorem lempertLeftInversesContinuous_def {D : Set E} (f : 𝔻 → D) :
    lempertLeftInversesContinuous f = {G : C(D, 𝔻) | IsLempertLeftInverse f G} := by rfl

@[simp, grind =] theorem mem_lempertLeftInversesContinuous {D : Set E} {f : 𝔻 → D}
    {G : C(D, 𝔻)} :
    G ∈ lempertLeftInversesContinuous f ↔ IsLempertLeftInverse f G := by exact Iff.rfl

/-- Path-connectedness of `lempertLeftInversesContinuous f` in the compact-open topology on
`C(D, 𝔻)` implies path-connectedness of `lempertLeftInverses f` in the product topology on
`D → 𝔻`. -/
theorem isPathConnected_lempertLeftInverses_of_compactOpen {D : Set E} {f : 𝔻 → D}
    (h : IsPathConnected (lempertLeftInversesContinuous f)) :
    IsPathConnected (lempertLeftInverses f) := by
  have himg : (fun G : C(D, 𝔻) ↦ (G : D → 𝔻)) '' lempertLeftInversesContinuous f =
      lempertLeftInverses f :=
    Set.ext fun G ↦ ⟨fun ⟨_, hG', hEq⟩ ↦ hEq ▸ (mem_lempertLeftInversesContinuous.mp hG'),
      fun hG ↦ ⟨⟨G, (mem_lempertLeftInverses.mp hG).isHolomorphicLeftInverse.continuous⟩, hG, rfl⟩⟩
  rw [← himg]
  exact h.image continuous_coeFun

end LempertLeftInverses

section UnitBallBenchmark

/-- Coordinate slice `z ↦ (z, 0)` into the 2D open unit ball `Metric.ball (0 : ℂ × ℂ) 1`. -/
def unitBallCoordDisc (z : 𝔻) : Metric.ball (0 : ℂ × ℂ) 1 :=
  ⟨((z : ℂ), 0), by simp [z.norm_lt_one]⟩

/-- Definitional unfolding of `unitBallCoordDisc`. -/
theorem unitBallCoordDisc_def (z : 𝔻) :
    unitBallCoordDisc z = ⟨((z : ℂ), 0), by simp [z.norm_lt_one]⟩ := by rfl

@[simp, grind =] theorem coe_unitBallCoordDisc (z : 𝔻) :
    (unitBallCoordDisc z : ℂ × ℂ) = ((z : ℂ), 0) := by rfl

/-- First-coordinate projection `(z, w) ↦ z` on `Metric.ball (0 : ℂ × ℂ) 1`. -/
def unitBallFstProj (q : Metric.ball (0 : ℂ × ℂ) 1) : 𝔻 :=
  UnitDisc.mk q.1.1 ((le_max_left ‖q.1.1‖ ‖q.1.2‖).trans_lt (mem_ball_zero_iff.mp q.2))

/-- Definitional unfolding of `unitBallFstProj`. -/
theorem unitBallFstProj_def (q : Metric.ball (0 : ℂ × ℂ) 1) :
    unitBallFstProj q =
      UnitDisc.mk q.1.1 ((le_max_left ‖q.1.1‖ ‖q.1.2‖).trans_lt (mem_ball_zero_iff.mp q.2)) := by
  rfl

@[simp, grind =] theorem coe_unitBallFstProj (q : Metric.ball (0 : ℂ × ℂ) 1) :
    (unitBallFstProj q : ℂ) = q.1.1 := by rfl

/-- Benchmark check: `unitBallFstProj` is a Lempert left inverse to `unitBallCoordDisc` on
`Metric.ball (0 : ℂ × ℂ) 1`. -/
theorem isLempertLeftInverse_unitBallCoordDisc :
    IsLempertLeftInverse unitBallCoordDisc unitBallFstProj := by
  have hhol : IsHolomorphicToDisc unitBallFstProj :=
    isHolomorphicToDisc_iff.mpr
      (isHolomorphicOnDomain_iff.mpr ⟨Prod.fst, differentiableOn_fst, fun _ ↦ rfl⟩)
  have hG : IsHolomorphicLeftInverse unitBallCoordDisc unitBallFstProj :=
    isHolomorphicLeftInverse_iff.mpr ⟨hhol, fun z ↦ by ext; simp⟩
  refine IsLempertLeftInverse.of_fibre_linear hG fun z ↦ ⟨LinearMap.fst ℂ ℂ ℂ, (z : ℂ), ?_, ?_⟩
  · intro h0
    exact one_ne_zero (by rw [← (by rw [h0]; rfl : (LinearMap.fst ℂ ℂ ℂ) (1, 0) = 0)]; rfl)
  · intro q; simp [← UnitDisc.coe_inj]

/-- Benchmark check: `unitBallCoordDisc` is a complex geodesic of `Metric.ball (0 : ℂ × ℂ) 1`. -/
theorem isComplexGeodesic_unitBallCoordDisc : IsComplexGeodesic unitBallCoordDisc :=
  isComplexGeodesic_iff.mpr
    ⟨isHolomorphicDisc_iff.mpr (Disc.isHolomorphic_coe.prodMk (Disc.isHolomorphic_const 0)),
      unitBallFstProj, isLempertLeftInverse_unitBallCoordDisc.isHolomorphicLeftInverse⟩

end UnitBallBenchmark

end Papers.arxiv_2610_34355
