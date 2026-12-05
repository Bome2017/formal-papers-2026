module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2608_00021.Preliminaries

/-!
# Left-Supported Locally $L^p$ and $C^k$ Spaces on $\mathbb{R}$

This module constructs the left-supported function spaces $L^p_{\mathrm{loc}, +}(\mathbb{R})$
(`LeftSupportedLocallyLp p`, $1 \le p \le \infty$) and $C^k_+(\mathbb{R})$
(`LeftSupportedContDiff k`, $k \in \mathbb{N}$), equipped with their strict inductive limit (LF)
locally convex topologies across fixed-threshold Fréchet subspaces, for Section 5 of *Unique
axiomatisation of fractional integral operators on the real line* by Ceren Özden and Arran Fernandez
(`arXiv:2608.00021v1`) inside `Papers.«arxiv-2608.00021»` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.00021».LeftSupportedLocallyLp`: equivalence classes in `LocallyLp p`
  vanishing a.e. to the left of some threshold, equipped with `IsInductiveSeminorm`,
  `inductiveSeminormFamily`, `withSeminorms`, `T2Space`, stagewise convergence
  `tendsto_of_threshold`, `continuous_linearMap_of_stagewise`, and
  `exists_threshold_of_isVonNBounded`.
- `Papers.«arxiv-2608.00021».LeftSupportedContDiff`: $C^k$ functions vanishing to the left of
  some threshold, with LF topology `withSeminorms`, `T2Space`, stagewise criteria, and continuous
  embedding `toLeftSupportedLocallyLp`.

## Source correspondence

- `arXiv:2608.00021v1`, Section 5 (`\label{Sec:Lploc}`, `\label{Thm:Lploc}`): function spaces $E$
  and $A = L^1_{\mathrm{loc}, +}(\mathbb{R})$.

## Formalization notes

- See `README.md#formalization-notes` (Erratum 1 on `\label{Prop:continuity}`: the inductive
  limit LF topology repairs the discontinuity of convolution in the `{q_K}`-subspace topology).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Bornology ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Pointwise Topology Uniformity

/-! ### Left-Supported $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$ Spaces -/

/-- The space $E = \{f \in L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C}) : \exists a \in \mathbb{R},
\mathrm{supp}(f) \subseteq [a, \infty)\}$ of locally $L^p$ functions with left-bounded
support. For $p = 1$ this is the ambient convolution kernel space $A$. -/
structure LeftSupportedLocallyLp (p : ℝ≥0∞) : Type where
  /-- The underlying equivalence class in $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$. -/
  toLocallyLp : LocallyLp p
  /-- Vanishing almost everywhere to the left of some threshold $a \in \mathbb{R}$. -/
  ae_eq_zero_Iio : ∃ a : ℝ, (toLocallyLp : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0

namespace LeftSupportedLocallyLp

section Algebra

variable {p : ℝ≥0∞}

/-- Coercion from `LeftSupportedLocallyLp p` to a measurable representative
$\mathbb{R} \to \mathbb{C}$. -/
instance instCoeFun : CoeFun (LeftSupportedLocallyLp p) (fun _ ↦ ℝ → ℂ) :=
  ⟨fun f ↦ (f.toLocallyLp : ℝ → ℂ)⟩

@[ext]
theorem ext {f g : LeftSupportedLocallyLp p} (h : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ)) : f = g := by
  cases f; cases g; congr 1; exact LocallyLp.ext h

/-- Injectivity of `toLocallyLp : LeftSupportedLocallyLp p → LocallyLp p`. -/
theorem toLocallyLp_injective :
    Function.Injective (toLocallyLp : LeftSupportedLocallyLp p → LocallyLp p) := by
  intro f g h; cases f; cases g; cases h; rfl

/-- Every element of `LeftSupportedLocallyLp p` vanishes a.e. to the left of some threshold
`a : ℝ`. -/
theorem exists_ae_eq_zero_Iio (f : LeftSupportedLocallyLp p) :
    ∃ a : ℝ, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := f.ae_eq_zero_Iio

/-- Bundle a `LocallyLp p` element together with a left-vanishing threshold. -/
def ofLocallyLp (f : LocallyLp p) (hf : ∃ a : ℝ, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    LeftSupportedLocallyLp p := ⟨f, hf⟩

lemma ofLocallyLp_def (f : LocallyLp p) (hf : ∃ a : ℝ, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    ofLocallyLp f hf = ⟨f, hf⟩ := by rfl

@[simp, grind =]
theorem toLocallyLp_ofLocallyLp (f : LocallyLp p)
    (hf : ∃ a : ℝ, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    (ofLocallyLp f hf).toLocallyLp = f := by rfl

/-- Addition preserves almost-everywhere vanishing to the left of `min a b` on `LocallyLp p`. -/
theorem ae_zero_add {a b : ℝ} {f g : LocallyLp p}
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hg : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    ((f + g : LocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio (min a b))] 0 := by
  filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_add f g),
    ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iio (min_le_left a b)) hf,
    ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iio (min_le_right a b)) hg] with x h1 h2 h3
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3, add_zero]

/-- Scalar multiplication preserves almost-everywhere vanishing to the left of `a` on
`LocallyLp p`. -/
theorem ae_zero_smul {a : ℝ} (c : ℂ) {f : LocallyLp p}
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    ((c • f : LocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
  filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_smul c f), hf] with x h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]

/-- Additive commutative group structure on `LeftSupportedLocallyLp p`. -/
instance instAddCommGroup : AddCommGroup (LeftSupportedLocallyLp p) where
  zero := ⟨0, ⟨0, ae_restrict_of_ae (LocallyLp.coeFn_zero (p := p))⟩⟩
  add f g := ⟨f.toLocallyLp + g.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
    exact ⟨min a b, ae_zero_add ha hb⟩⟩
  neg f := ⟨-f.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; exact ⟨a, by simpa using ae_zero_smul (-1 : ℂ) ha⟩⟩
  sub f g := ⟨f.toLocallyLp - g.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
    exact ⟨min a b, by
      rw [sub_eq_add_neg]; exact ae_zero_add ha (by simpa using ae_zero_smul (-1 : ℂ) hb)⟩⟩
  nsmul n f := ⟨n • f.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
    rw [← Nat.cast_smul_eq_nsmul ℂ n]; exact ⟨a, ae_zero_smul (n : ℂ) ha⟩⟩
  zsmul n f := ⟨n • f.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
    rw [← Int.cast_smul_eq_zsmul ℂ n]; exact ⟨a, ae_zero_smul (n : ℂ) ha⟩⟩
  add_assoc _ _ _ := toLocallyLp_injective (add_assoc _ _ _)
  zero_add _ := toLocallyLp_injective (zero_add _)
  add_zero _ := toLocallyLp_injective (add_zero _)
  neg_add_cancel _ := toLocallyLp_injective (neg_add_cancel _)
  add_comm _ _ := toLocallyLp_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toLocallyLp_injective (sub_eq_add_neg _ _)
  nsmul_zero _ := toLocallyLp_injective (zero_smul ℕ _)
  nsmul_succ _ _ := toLocallyLp_injective (succ_nsmul _ _)
  zsmul_zero' _ := toLocallyLp_injective (zero_smul ℤ _)
  zsmul_succ' _ _ := toLocallyLp_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toLocallyLp_injective (SubNegMonoid.zsmul_neg' _ _)

/-- Complex vector space structure on `LeftSupportedLocallyLp p`. -/
instance instModuleComplex : Module ℂ (LeftSupportedLocallyLp p) where
  smul c f := ⟨c • f.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; exact ⟨a, ae_zero_smul c ha⟩⟩
  one_smul f := toLocallyLp_injective (one_smul ℂ f.toLocallyLp)
  mul_smul c d f := toLocallyLp_injective (mul_smul c d f.toLocallyLp)
  smul_zero c := toLocallyLp_injective (smul_zero c)
  smul_add c f g := toLocallyLp_injective (smul_add c f.toLocallyLp g.toLocallyLp)
  add_smul c d f := toLocallyLp_injective (add_smul c d f.toLocallyLp)
  zero_smul f := toLocallyLp_injective (zero_smul ℂ f.toLocallyLp)

/-- Real vector space structure on `LeftSupportedLocallyLp p`. -/
instance instModuleReal : Module ℝ (LeftSupportedLocallyLp p) :=
  Module.compHom (LeftSupportedLocallyLp p) (algebraMap ℝ ℂ)

/-- Scalar tower `IsScalarTower ℝ ℂ (LeftSupportedLocallyLp p)`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LeftSupportedLocallyLp p) where
  smul_assoc r c f := toLocallyLp_injective (by
    change (algebraMap ℝ ℂ r * c) • f.toLocallyLp = algebraMap ℝ ℂ r • (c • f.toLocallyLp)
    rw [mul_smul])

@[simp] lemma toLocallyLp_zero : (0 : LeftSupportedLocallyLp p).toLocallyLp = 0 := rfl
@[simp] lemma toLocallyLp_add (f g : LeftSupportedLocallyLp p) :
    (f + g).toLocallyLp = f.toLocallyLp + g.toLocallyLp := rfl
@[simp] lemma toLocallyLp_neg (f : LeftSupportedLocallyLp p) :
    (-f).toLocallyLp = -f.toLocallyLp := rfl
@[simp] lemma toLocallyLp_sub (f g : LeftSupportedLocallyLp p) :
    (f - g).toLocallyLp = f.toLocallyLp - g.toLocallyLp := rfl
@[simp] lemma toLocallyLp_smul (c : ℂ) (f : LeftSupportedLocallyLp p) :
    (c • f).toLocallyLp = c • f.toLocallyLp := rfl

/-- Subtraction preserves almost-everywhere vanishing to the left of `a` on
`LeftSupportedLocallyLp p`. -/
theorem ae_zero_sub {a : ℝ} {f g : LeftSupportedLocallyLp p}
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hg : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    ((f - g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
  have hneg : ((-g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
    have h1 := ae_zero_smul (-1 : ℂ) hg; simpa [neg_one_smul] using h1
  simpa [sub_eq_add_neg, min_self] using ae_zero_add hf hneg

end Algebra

section Topology

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The compact-subset $L^p$ seminorm $q_K(f) = \|f\|_{L^p(K)}$ on `LeftSupportedLocallyLp p`. -/
def compactSeminorm (K : Compacts ℝ) : Seminorm ℂ (LeftSupportedLocallyLp p) where
  toFun f := LocallyLp.compactSeminorm p K f.toLocallyLp
  map_zero' := map_zero _
  add_le' f g := map_add_le_add (LocallyLp.compactSeminorm p K) f.toLocallyLp g.toLocallyLp
  neg' f := map_neg_eq_map (LocallyLp.compactSeminorm p K) f.toLocallyLp
  smul' c f := map_smul_eq_mul (LocallyLp.compactSeminorm p K) c f.toLocallyLp

lemma compactSeminorm_def (K : Compacts ℝ) (f : LeftSupportedLocallyLp p) :
    compactSeminorm p K f = LocallyLp.compactSeminorm p K f.toLocallyLp := by rfl

@[simp, grind =]
theorem compactSeminorm_apply (K : Compacts ℝ) (f : LeftSupportedLocallyLp p) :
    compactSeminorm p K f = (eLpNorm (f : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal := by rfl

/-- A `ℂ`-seminorm `q` on `LeftSupportedLocallyLp p` is an inductive-limit seminorm if for every
left threshold `a : ℝ`, its restriction to `{f | f = 0 a.e. on Iio a}` is continuous in the
`LocallyLp p` subspace topology. -/
def IsInductiveSeminorm (q : Seminorm ℂ (LeftSupportedLocallyLp p)) : Prop :=
  ∀ a : ℝ, Continuous[TopologicalSpace.induced
    (fun f : {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} ↦
      f.1.toLocallyLp) inferInstance, inferInstance] (fun f ↦ q f.1)

lemma isInductiveSeminorm_def (q : Seminorm ℂ (LeftSupportedLocallyLp p)) :
    IsInductiveSeminorm p q =
      ∀ a : ℝ, Continuous[TopologicalSpace.induced
        (fun f : {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} ↦
          f.1.toLocallyLp) inferInstance, inferInstance] (fun f ↦ q f.1) := by rfl

/-- Canonical family of all inductive-limit `ℂ`-seminorms on `LeftSupportedLocallyLp p`. -/
def inductiveSeminormFamily :
    SeminormFamily ℂ (LeftSupportedLocallyLp p)
      {q : Seminorm ℂ (LeftSupportedLocallyLp p) // IsInductiveSeminorm p q} :=
  fun q ↦ q.1

lemma inductiveSeminormFamily_def :
    inductiveSeminormFamily p =
      fun q : {q : Seminorm ℂ (LeftSupportedLocallyLp p) // IsInductiveSeminorm p q} ↦ q.1 := by
  rfl

@[simp, grind =]
theorem inductiveSeminormFamily_apply
    (q : {q : Seminorm ℂ (LeftSupportedLocallyLp p) // IsInductiveSeminorm p q}) :
    inductiveSeminormFamily p q = q.1 := by rfl

/-- Canonical strict inductive limit locally convex topology on `LeftSupportedLocallyLp p`. -/
instance instTopologicalSpace : TopologicalSpace (LeftSupportedLocallyLp p) :=
  (inductiveSeminormFamily p).moduleFilterBasis.topology

/-- The topology of `LeftSupportedLocallyLp p` is generated by `inductiveSeminormFamily p`. -/
theorem withSeminorms : WithSeminorms (inductiveSeminormFamily p) := ⟨rfl⟩

/-- `LeftSupportedLocallyLp p` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LeftSupportedLocallyLp p) :=
  (withSeminorms p).isTopologicalAddGroup

/-- Canonical right uniform structure on `LeftSupportedLocallyLp p`. -/
instance instUniformSpace : UniformSpace (LeftSupportedLocallyLp p) :=
  IsTopologicalAddGroup.rightUniformSpace (LeftSupportedLocallyLp p)

/-- `LeftSupportedLocallyLp p` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (LeftSupportedLocallyLp p) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous `ℂ`-scalar multiplication on `LeftSupportedLocallyLp p`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (LeftSupportedLocallyLp p) :=
  (withSeminorms p).continuousSMul

/-- Continuous `ℝ`-scalar multiplication on `LeftSupportedLocallyLp p`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LeftSupportedLocallyLp p) where
  continuous_smul := by
    have heq : (fun q : ℝ × LeftSupportedLocallyLp p ↦ q.1 • q.2) =
        fun q : ℝ × LeftSupportedLocallyLp p ↦ (q.1 : ℂ) • q.2 := by
      ext1 q; apply toLocallyLp_injective
      change (algebraMap ℝ ℂ q.1) • q.2.toLocallyLp = (q.1 : ℂ) • q.2.toLocallyLp; rfl
    rw [heq]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `LeftSupportedLocallyLp p` is a polynormable `ℂ`-module. -/
instance instPolynormableSpace : PolynormableSpace ℂ (LeftSupportedLocallyLp p) :=
  (withSeminorms p).toPolynormableSpace

/-- `LeftSupportedLocallyLp p` is a locally convex real topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (LeftSupportedLocallyLp p) :=
  (withSeminorms p).toLocallyConvexSpace

/-- Every compact seminorm `compactSeminorm p K` is an inductive-limit seminorm. -/
theorem isInductiveSeminorm_compactSeminorm (K : Compacts ℝ) :
    IsInductiveSeminorm p (compactSeminorm p K) := fun a ↦ by
  let tStage : TopologicalSpace
      {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} :=
    TopologicalSpace.induced (fun f ↦ f.1.toLocallyLp) inferInstance
  change Continuous[tStage, inferInstance]
    (fun f ↦ LocallyLp.compactSeminorm p K f.1.toLocallyLp)
  exact ((LocallyLp.withSeminorms_compactSeminorm p).continuous_seminorm K).comp
    continuous_induced_dom

/-- Continuity of `compactSeminorm p K` on `LeftSupportedLocallyLp p`. -/
theorem continuous_compactSeminorm (K : Compacts ℝ) : Continuous (compactSeminorm p K) :=
  (withSeminorms p).continuous_seminorm
    ⟨compactSeminorm p K, isInductiveSeminorm_compactSeminorm p K⟩

/-- The forgetful inclusion `LeftSupportedLocallyLp p → LocallyLp p` is continuous. -/
theorem continuous_toLocallyLp :
    Continuous (toLocallyLp : LeftSupportedLocallyLp p → LocallyLp p) := by
  let valLM : LeftSupportedLocallyLp p →ₗ[ℂ] LocallyLp p :=
    { toFun := toLocallyLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((LocallyLp.withSeminorms_compactSeminorm p).continuous_iff_continuous_comp valLM).mpr
    fun K ↦ continuous_compactSeminorm p K

/-- `LeftSupportedLocallyLp p` is a Hausdorff (`T2Space`) topological vector space. -/
instance instT2Space : T2Space (LeftSupportedLocallyLp p) :=
  T2Space.of_injective_continuous toLocallyLp_injective (continuous_toLocallyLp p)

/-- Fixed-threshold convergence criterion on `LeftSupportedLocallyLp p`. -/
theorem tendsto_of_threshold (a : ℝ) {ι : Type*} {l : Filter ι}
    {u : ι → LeftSupportedLocallyLp p} {f : LeftSupportedLocallyLp p}
    (hu : ∀ i, (u i : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hlim : Tendsto (fun i ↦ (u i).toLocallyLp) l (𝓝 f.toLocallyLp)) :
    Tendsto u l (𝓝 f) := by
  rw [(withSeminorms p).tendsto_nhds u f]
  intro q ε hε
  let subStage := {g : LeftSupportedLocallyLp p // (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0}
  let tStage : TopologicalSpace subStage :=
    TopologicalSpace.induced (fun g : subStage ↦ g.1.toLocallyLp) inferInstance
  have hsub_lim :
      Tendsto (fun i ↦ (⟨u i, hu i⟩ : subStage)) l (@nhds subStage tStage ⟨f, hf⟩) := by
    rw [nhds_induced, tendsto_comap_iff]; exact hlim
  have hneg : ((-f : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
    have h1 := ae_zero_smul (-1 : ℂ) hf; simpa [neg_one_smul] using h1
  let subMap : subStage → subStage := fun g ↦
    ⟨g.1 - f, by rw [sub_eq_add_neg]; simpa [min_self] using ae_zero_add g.2 hneg⟩
  have hsubMap : Continuous[tStage, tStage] subMap := by
    rw [continuous_induced_rng]; exact continuous_induced_dom.sub continuous_const
  have hq_lim : Tendsto (fun i ↦ q.1 (u i - f)) l (𝓝 (q.1 (f - f))) :=
    (((q.2 a).comp hsubMap).tendsto ⟨f, hf⟩).comp hsub_lim
  rw [sub_self, map_zero] at hq_lim
  exact hq_lim.eventually (gt_mem_nhds hε)

/-- Universal stagewise linear continuity criterion out of `LeftSupportedLocallyLp p`. -/
theorem continuous_linearMap_of_stagewise {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [PolynormableSpace ℂ Y] (L : LeftSupportedLocallyLp p →ₗ[ℂ] Y)
    (h : ∀ a : ℝ, Continuous[TopologicalSpace.induced
      (fun f : {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} ↦
        f.1.toLocallyLp) inferInstance, inferInstance] (fun f ↦ L f.1)) :
    Continuous L := by
  rw [(PolynormableSpace.withSeminorms ℂ Y).continuous_iff_continuous_comp L]
  intro r
  refine (withSeminorms p).continuous_seminorm ⟨r.1.comp L, fun a ↦ ?_⟩
  let tStage : TopologicalSpace
      {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} :=
    TopologicalSpace.induced (fun f ↦ f.1.toLocallyLp) inferInstance
  change Continuous[tStage, inferInstance] (r.1 ∘ fun f ↦ L f.1)
  exact (r.2).comp (h a)

/-- Every von Neumann bounded subset `B ⊆ LeftSupportedLocallyLp p` admits a uniform left support
threshold `a : ℝ`. -/
theorem exists_threshold_of_isVonNBounded {B : Set (LeftSupportedLocallyLp p)}
    (hB : IsVonNBounded ℂ B) :
    ∃ a : ℝ, ∀ f ∈ B, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ f ∈ B, ∃ k : ℕ,
      0 < compactSeminorm p
        ⟨Icc (-(m : ℝ) - ((k : ℝ) + 1)) (-(m : ℝ) - 1 / ((k : ℝ) + 1)), isCompact_Icc⟩ f := by
    intro m; obtain ⟨f, hfB, hf⟩ := hnot (-(m : ℝ))
    have hcov : Iio (-(m : ℝ)) =
        ⋃ k : ℕ, Icc (-(m : ℝ) - ((k : ℝ) + 1)) (-(m : ℝ) - 1 / ((k : ℝ) + 1)) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Icc]
      refine ⟨fun hx ↦ ?_, fun ⟨k, _, hk2⟩ ↦
        lt_of_le_of_lt hk2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt (-(m : ℝ) - x)
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨max k₁ k₂, ?_, ?_⟩
      · have hle : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
        linarith
      · have hle : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
        have := one_div_le_one_div_of_le (by positivity)
          (by linarith : (k₂ : ℝ) + 1 ≤ (max k₁ k₂ : ℕ) + 1)
        linarith
    by_contra! hall; apply hf; rw [EventuallyEq, hcov, ae_restrict_iUnion_iff]; intro k
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
    exact (lpNorm_eq_zero (f.toLocallyLp.2 _) hp0).mp
      (le_antisymm (hall f hfB k) (apply_nonneg (compactSeminorm p _) f))
  choose f hfB k hk using hex
  let K : ℕ → Compacts ℝ := fun m ↦
    ⟨Icc (-(m : ℝ) - ((k m : ℝ) + 1)) (-(m : ℝ) - 1 / ((k m : ℝ) + 1)), isCompact_Icc⟩
  let w : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / compactSeminorm p (K m) (f m)
  have hw0 : ∀ m, 0 ≤ w m := fun m ↦ div_nonneg (by positivity) (hk m).le
  have hsum_eq : ∀ (g : LeftSupportedLocallyLp p) {a : ℝ},
      (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 → ∀ N : ℕ, -a < (N : ℝ) →
        ∑' m : ℕ, w m * compactSeminorm p (K m) g =
          ∑ m ∈ Finset.range N, w m * compactSeminorm p (K m) g := by
    intro g a hg N hN; refine tsum_eq_sum fun m hm ↦ ?_
    have hge : N ≤ m := not_lt.mp (Finset.mem_range.not.mp hm)
    have hsub : (K m : Set ℝ) ⊆ Iio a := fun x hx ↦ lt_of_le_of_lt hx.2 (by
      have : (0 : ℝ) < 1 / ((k m : ℝ) + 1) := by positivity
      have : -a < (m : ℝ) := hN.trans_le (by exact_mod_cast hge)
      linarith)
    simp [compactSeminorm_apply, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg)]
  let q : Seminorm ℂ (LeftSupportedLocallyLp p) :=
    { toFun g := ∑' m : ℕ, w m * compactSeminorm p (K m) g
      map_zero' := by simp only [map_zero, mul_zero, tsum_zero]
      add_le' g₁ g₂ := by
        obtain ⟨a₁, ha₁⟩ := g₁.ae_eq_zero_Iio; obtain ⟨a₂, ha₂⟩ := g₂.ae_eq_zero_Iio
        let a := min a₁ a₂; obtain ⟨N, hN⟩ := exists_nat_gt (-a)
        rw [hsum_eq (g₁ + g₂) (ae_zero_add ha₁ ha₂) N hN,
          hsum_eq g₁ (ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iio (min_le_left _ _)) ha₁)
            N hN,
          hsum_eq g₂ (ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iio (min_le_right _ _)) ha₂)
            N hN,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦
          (mul_le_mul_of_nonneg_left (map_add_le_add (compactSeminorm p (K m)) g₁ g₂)
            (hw0 m)).trans_eq (mul_add _ _ _)
      neg' g := by simp only [map_neg_eq_map]
      smul' c g := by
        obtain ⟨a, ha⟩ := g.ae_eq_zero_Iio; obtain ⟨N, hN⟩ := exists_nat_gt (-a)
        change ∑' m : ℕ, w m * compactSeminorm p (K m) (c • g) =
          ‖c‖ * ∑' m : ℕ, w m * compactSeminorm p (K m) g
        rw [hsum_eq (c • g) (ae_zero_smul c ha) N hN, hsum_eq g ha N hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [map_smul_eq_mul (compactSeminorm p (K m))]; ring }
  have hq : IsInductiveSeminorm p q := fun a ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (-a)
    let tStage : TopologicalSpace
        {g : LeftSupportedLocallyLp p // (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} :=
      TopologicalSpace.induced (fun g ↦ g.1.toLocallyLp) inferInstance
    have heq : (fun g : {g : LeftSupportedLocallyLp p //
        (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0} ↦ q g.1) =
        fun g ↦ ∑ m ∈ Finset.range N, w m * compactSeminorm p (K m) g.1 :=
      funext fun g ↦ hsum_eq g.1 g.2 N hN
    change Continuous[tStage, inferInstance] _; rw [heq]
    exact continuous_finsetSum _ fun m _ ↦
      continuous_const.mul (isInductiveSeminorm_compactSeminorm p (K m) a)
  obtain ⟨R, -, hRB⟩ := ((withSeminorms p).isVonNBounded_iff_seminorm_bounded.mp hB) ⟨q, hq⟩
  obtain ⟨m, hm⟩ := exists_nat_ge R; obtain ⟨a, ha⟩ := (f m).ae_eq_zero_Iio
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-a); let N := max N₀ (m + 1)
  have hterm : w m * compactSeminorm p (K m) (f m) = (m : ℝ) + 1 := div_mul_cancel₀ _ (hk m).ne'
  have hle_sum : w m * compactSeminorm p (K m) (f m) ≤
      ∑ j ∈ Finset.range N, w j * compactSeminorm p (K j) (f m) :=
    Finset.single_le_sum (f := fun j ↦ w j * compactSeminorm p (K j) (f m))
      (fun j _ ↦ mul_nonneg (hw0 j) (apply_nonneg _ _))
      (Finset.mem_range.mpr (lt_of_lt_of_le (lt_add_one m) (le_max_right _ _)))
  have hq_eq : q (f m) = ∑ j ∈ Finset.range N, w j * compactSeminorm p (K j) (f m) :=
    hsum_eq (f m) ha N (hN₀.trans_le (by exact_mod_cast le_max_left N₀ (m + 1)))
  have hlt : q (f m) < R := hRB (f m) (hfB m)
  linarith

end Topology

end LeftSupportedLocallyLp

/-! ### Left-Supported $C^k(\mathbb{R}, \mathbb{C})$ Spaces -/

/-- The space $E = \{f \in C^k(\mathbb{R}, \mathbb{C}) : \exists a \in \mathbb{R},
\mathrm{supp}(f) \subseteq [a, \infty)\}$ of $C^k$ functions with left-bounded support. -/
structure LeftSupportedContDiff (k : ℕ) : Type where
  /-- The underlying $C^k$-smooth function in `ContDiffSpace k`. -/
  toContDiffSpace : ContDiffSpace k
  /-- Vanishing strictly to the left of some threshold $a \in \mathbb{R}$. -/
  eq_zero_of_lt : ∃ a : ℝ, ∀ x < a, toContDiffSpace x = 0

namespace LeftSupportedContDiff

section Algebra

variable {k : ℕ}

/-- Function-like coercion `LeftSupportedContDiff k → ℝ → ℂ`. -/
instance instFunLike : FunLike (LeftSupportedContDiff k) ℝ ℂ where
  coe f := f.toContDiffSpace
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.ext' h

@[ext]
theorem ext {f g : LeftSupportedContDiff k} (h : ∀ x : ℝ, f x = g x) : f = g := DFunLike.ext f g h

/-- Injectivity of `toContDiffSpace : LeftSupportedContDiff k → ContDiffSpace k`. -/
theorem toContDiffSpace_injective :
    Function.Injective (toContDiffSpace : LeftSupportedContDiff k → ContDiffSpace k) := by
  intro f g h; cases f; cases g; cases h; rfl

/-- Every `f : LeftSupportedContDiff k` is $C^k$-smooth on $\mathbb{R}$. -/
theorem contDiff (f : LeftSupportedContDiff k) : ContDiff ℝ k f := f.toContDiffSpace.contDiff

/-- Every `f : LeftSupportedContDiff k` vanishes strictly to the left of some threshold
`a : ℝ`. -/
theorem exists_eq_zero_of_lt (f : LeftSupportedContDiff k) : ∃ a : ℝ, ∀ x < a, f x = 0 :=
  f.eq_zero_of_lt

/-- Bundle a `ContDiffSpace k` element together with a left-vanishing threshold. -/
def ofContDiffSpace (f : ContDiffSpace k) (hf : ∃ a : ℝ, ∀ x < a, f x = 0) :
    LeftSupportedContDiff k := ⟨f, hf⟩

lemma ofContDiffSpace_def (f : ContDiffSpace k) (hf : ∃ a : ℝ, ∀ x < a, f x = 0) :
    ofContDiffSpace f hf = ⟨f, hf⟩ := by rfl

@[simp, grind =]
theorem toContDiffSpace_ofContDiffSpace (f : ContDiffSpace k) (hf : ∃ a : ℝ, ∀ x < a, f x = 0) :
    (ofContDiffSpace f hf).toContDiffSpace = f := by rfl

/-- Additive commutative group structure on `LeftSupportedContDiff k`. -/
instance instAddCommGroup : AddCommGroup (LeftSupportedContDiff k) where
  zero := ⟨0, ⟨0, fun _ _ ↦ rfl⟩⟩
  add f g := ⟨f.toContDiffSpace + g.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; obtain ⟨b, hb⟩ := g.eq_zero_of_lt
    exact ⟨min a b, fun x hx ↦ by
      simp [ha x (hx.trans_le (min_le_left a b)), hb x (hx.trans_le (min_le_right a b))]⟩⟩
  neg f := ⟨-f.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; exact ⟨a, fun x hx ↦ by simp [ha x hx]⟩⟩
  sub f g := ⟨f.toContDiffSpace - g.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; obtain ⟨b, hb⟩ := g.eq_zero_of_lt
    exact ⟨min a b, fun x hx ↦ by
      simp [ha x (hx.trans_le (min_le_left a b)), hb x (hx.trans_le (min_le_right a b))]⟩⟩
  nsmul n f := ⟨n • f.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; rw [← Nat.cast_smul_eq_nsmul ℂ n]
    exact ⟨a, fun x hx ↦ by simp [ha x hx]⟩⟩
  zsmul n f := ⟨n • f.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; rw [← Int.cast_smul_eq_zsmul ℂ n]
    exact ⟨a, fun x hx ↦ by simp [ha x hx]⟩⟩
  add_assoc _ _ _ := toContDiffSpace_injective (add_assoc _ _ _)
  zero_add _ := toContDiffSpace_injective (zero_add _)
  add_zero _ := toContDiffSpace_injective (add_zero _)
  neg_add_cancel _ := toContDiffSpace_injective (neg_add_cancel _)
  add_comm _ _ := toContDiffSpace_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toContDiffSpace_injective (sub_eq_add_neg _ _)
  nsmul_zero _ := toContDiffSpace_injective (zero_smul ℕ _)
  nsmul_succ _ _ := toContDiffSpace_injective (succ_nsmul _ _)
  zsmul_zero' _ := toContDiffSpace_injective (zero_smul ℤ _)
  zsmul_succ' _ _ := toContDiffSpace_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toContDiffSpace_injective (SubNegMonoid.zsmul_neg' _ _)

/-- Complex vector space structure on `LeftSupportedContDiff k`. -/
instance instModuleComplex : Module ℂ (LeftSupportedContDiff k) where
  smul c f := ⟨c • f.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt; exact ⟨a, fun x hx ↦ by simp [ha x hx]⟩⟩
  one_smul f := toContDiffSpace_injective (one_smul ℂ f.toContDiffSpace)
  mul_smul c d f := toContDiffSpace_injective (mul_smul c d f.toContDiffSpace)
  smul_zero c := toContDiffSpace_injective (smul_zero c)
  smul_add c f g := toContDiffSpace_injective (smul_add c f.toContDiffSpace g.toContDiffSpace)
  add_smul c d f := toContDiffSpace_injective (add_smul c d f.toContDiffSpace)
  zero_smul f := toContDiffSpace_injective (zero_smul ℂ f.toContDiffSpace)

/-- Real vector space structure on `LeftSupportedContDiff k`. -/
instance instModuleReal : Module ℝ (LeftSupportedContDiff k) :=
  Module.compHom (LeftSupportedContDiff k) (algebraMap ℝ ℂ)

/-- Scalar tower `IsScalarTower ℝ ℂ (LeftSupportedContDiff k)`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LeftSupportedContDiff k) where
  smul_assoc r c f := toContDiffSpace_injective (by
    change (algebraMap ℝ ℂ r * c) • f.toContDiffSpace = algebraMap ℝ ℂ r • (c • f.toContDiffSpace)
    rw [mul_smul])

@[simp] lemma zero_apply (x : ℝ) : (0 : LeftSupportedContDiff k) x = 0 := rfl
@[simp] lemma add_apply (f g : LeftSupportedContDiff k) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : LeftSupportedContDiff k) (x : ℝ) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : LeftSupportedContDiff k) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℂ) (f : LeftSupportedContDiff k) (x : ℝ) : (c • f) x = c * f x := rfl

@[simp] lemma toContDiffSpace_zero : (0 : LeftSupportedContDiff k).toContDiffSpace = 0 := rfl
@[simp] lemma toContDiffSpace_add (f g : LeftSupportedContDiff k) :
    (f + g).toContDiffSpace = f.toContDiffSpace + g.toContDiffSpace := rfl
@[simp] lemma toContDiffSpace_neg (f : LeftSupportedContDiff k) :
    (-f).toContDiffSpace = -f.toContDiffSpace := rfl
@[simp] lemma toContDiffSpace_sub (f g : LeftSupportedContDiff k) :
    (f - g).toContDiffSpace = f.toContDiffSpace - g.toContDiffSpace := rfl
@[simp] lemma toContDiffSpace_smul (c : ℂ) (f : LeftSupportedContDiff k) :
    (c • f).toContDiffSpace = c • f.toContDiffSpace := rfl

end Algebra

section Topology

variable (k : ℕ)

/-- The compact-subset $C^k$ seminorm $q_K(f) = \sum_{j=0}^k \sup_{x \in K} \|f^{(j)}(x)\|$ on
`LeftSupportedContDiff k`. -/
def compactSeminorm (K : Compacts ℝ) : Seminorm ℂ (LeftSupportedContDiff k) where
  toFun f := ContDiffSpace.compactSeminorm k K f.toContDiffSpace
  map_zero' := map_zero _
  add_le' f g :=
    map_add_le_add (ContDiffSpace.compactSeminorm k K) f.toContDiffSpace g.toContDiffSpace
  neg' f := map_neg_eq_map (ContDiffSpace.compactSeminorm k K) f.toContDiffSpace
  smul' c f := map_smul_eq_mul (ContDiffSpace.compactSeminorm k K) c f.toContDiffSpace

lemma compactSeminorm_def (K : Compacts ℝ) (f : LeftSupportedContDiff k) :
    compactSeminorm k K f = ContDiffSpace.compactSeminorm k K f.toContDiffSpace := by rfl

@[simp, grind =]
theorem compactSeminorm_apply (K : Compacts ℝ) (f : LeftSupportedContDiff k) :
    compactSeminorm k K f =
      ∑ j ∈ Finset.range (k + 1), sSup ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ)) := by rfl

/-- A `ℂ`-seminorm `q` on `LeftSupportedContDiff k` is an inductive-limit seminorm if for every
left threshold `a : ℝ`, its restriction to `{f | ∀ x < a, f x = 0}` is continuous in the
`ContDiffSpace k` subspace topology. -/
def IsInductiveSeminorm (q : Seminorm ℂ (LeftSupportedContDiff k)) : Prop :=
  ∀ a : ℝ, Continuous[TopologicalSpace.induced
    (fun f : {f : LeftSupportedContDiff k // ∀ x < a, f x = 0} ↦ f.1.toContDiffSpace)
    inferInstance, inferInstance] (fun f ↦ q f.1)

lemma isInductiveSeminorm_def (q : Seminorm ℂ (LeftSupportedContDiff k)) :
    IsInductiveSeminorm k q =
      ∀ a : ℝ, Continuous[TopologicalSpace.induced
        (fun f : {f : LeftSupportedContDiff k // ∀ x < a, f x = 0} ↦ f.1.toContDiffSpace)
        inferInstance, inferInstance] (fun f ↦ q f.1) := by rfl

/-- Canonical family of all inductive-limit `ℂ`-seminorms on `LeftSupportedContDiff k`. -/
def inductiveSeminormFamily :
    SeminormFamily ℂ (LeftSupportedContDiff k)
      {q : Seminorm ℂ (LeftSupportedContDiff k) // IsInductiveSeminorm k q} :=
  fun q ↦ q.1

lemma inductiveSeminormFamily_def :
    inductiveSeminormFamily k =
      fun q : {q : Seminorm ℂ (LeftSupportedContDiff k) // IsInductiveSeminorm k q} ↦ q.1 := by rfl

@[simp, grind =]
theorem inductiveSeminormFamily_apply
    (q : {q : Seminorm ℂ (LeftSupportedContDiff k) // IsInductiveSeminorm k q}) :
    inductiveSeminormFamily k q = q.1 := by rfl

/-- Canonical strict inductive limit locally convex topology on `LeftSupportedContDiff k`. -/
instance instTopologicalSpace : TopologicalSpace (LeftSupportedContDiff k) :=
  (inductiveSeminormFamily k).moduleFilterBasis.topology

/-- The topology of `LeftSupportedContDiff k` is generated by `inductiveSeminormFamily k`. -/
theorem withSeminorms : WithSeminorms (inductiveSeminormFamily k) := ⟨rfl⟩

/-- `LeftSupportedContDiff k` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LeftSupportedContDiff k) :=
  (withSeminorms k).isTopologicalAddGroup

/-- Canonical right uniform structure on `LeftSupportedContDiff k`. -/
instance instUniformSpace : UniformSpace (LeftSupportedContDiff k) :=
  IsTopologicalAddGroup.rightUniformSpace (LeftSupportedContDiff k)

/-- `LeftSupportedContDiff k` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (LeftSupportedContDiff k) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous `ℂ`-scalar multiplication on `LeftSupportedContDiff k`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (LeftSupportedContDiff k) :=
  (withSeminorms k).continuousSMul

/-- Continuous `ℝ`-scalar multiplication on `LeftSupportedContDiff k`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LeftSupportedContDiff k) where
  continuous_smul := by
    have heq : (fun q : ℝ × LeftSupportedContDiff k ↦ q.1 • q.2) =
        fun q : ℝ × LeftSupportedContDiff k ↦ (q.1 : ℂ) • q.2 := by
      ext1 q; apply toContDiffSpace_injective
      change (algebraMap ℝ ℂ q.1) • q.2.toContDiffSpace = (q.1 : ℂ) • q.2.toContDiffSpace; rfl
    rw [heq]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `LeftSupportedContDiff k` is a polynormable `ℂ`-module. -/
instance instPolynormableSpace : PolynormableSpace ℂ (LeftSupportedContDiff k) :=
  (withSeminorms k).toPolynormableSpace

/-- `LeftSupportedContDiff k` is a locally convex real topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (LeftSupportedContDiff k) :=
  (withSeminorms k).toLocallyConvexSpace

/-- Every compact seminorm `compactSeminorm k K` is an inductive-limit seminorm. -/
theorem isInductiveSeminorm_compactSeminorm (K : Compacts ℝ) :
    IsInductiveSeminorm k (compactSeminorm k K) := fun a ↦ by
  let tStage : TopologicalSpace {f : LeftSupportedContDiff k // ∀ x < a, f x = 0} :=
    TopologicalSpace.induced (fun f ↦ f.1.toContDiffSpace) inferInstance
  change Continuous[tStage, inferInstance]
    (fun f ↦ ContDiffSpace.compactSeminorm k K f.1.toContDiffSpace)
  exact ((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm K).comp
    continuous_induced_dom

/-- Continuity of `compactSeminorm k K` on `LeftSupportedContDiff k`. -/
theorem continuous_compactSeminorm (K : Compacts ℝ) : Continuous (compactSeminorm k K) :=
  (withSeminorms k).continuous_seminorm
    ⟨compactSeminorm k K, isInductiveSeminorm_compactSeminorm k K⟩

/-- The forgetful inclusion `LeftSupportedContDiff k → ContDiffSpace k` is continuous. -/
theorem continuous_toContDiffSpace :
    Continuous (toContDiffSpace : LeftSupportedContDiff k → ContDiffSpace k) := by
  let valLM : LeftSupportedContDiff k →ₗ[ℂ] ContDiffSpace k :=
    { toFun := toContDiffSpace, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_iff_continuous_comp valLM).mpr
    fun K ↦ continuous_compactSeminorm k K

/-- `LeftSupportedContDiff k` is a Hausdorff (`T2Space`) topological vector space. -/
instance instT2Space : T2Space (LeftSupportedContDiff k) :=
  T2Space.of_injective_continuous toContDiffSpace_injective (continuous_toContDiffSpace k)

/-- Fixed-threshold convergence criterion on `LeftSupportedContDiff k`. -/
theorem tendsto_of_threshold (a : ℝ) {ι : Type*} {l : Filter ι}
    {u : ι → LeftSupportedContDiff k} {f : LeftSupportedContDiff k}
    (hu : ∀ i x, x < a → u i x = 0) (hf : ∀ x < a, f x = 0)
    (hlim : Tendsto (fun i ↦ (u i).toContDiffSpace) l (𝓝 f.toContDiffSpace)) :
    Tendsto u l (𝓝 f) := by
  rw [(withSeminorms k).tendsto_nhds u f]
  intro q ε hε
  let subStage := {g : LeftSupportedContDiff k // ∀ x < a, g x = 0}
  let tStage : TopologicalSpace subStage :=
    TopologicalSpace.induced (fun g : subStage ↦ g.1.toContDiffSpace) inferInstance
  have hsub_lim :
      Tendsto (fun i ↦ (⟨u i, hu i⟩ : subStage)) l (@nhds subStage tStage ⟨f, hf⟩) := by
    rw [nhds_induced, tendsto_comap_iff]; exact hlim
  let subMap : subStage → subStage :=
    fun g ↦ ⟨g.1 - f, fun x hx ↦ by simp [g.2 x hx, hf x hx]⟩
  have hsubMap : Continuous[tStage, tStage] subMap := by
    rw [continuous_induced_rng]; exact continuous_induced_dom.sub continuous_const
  have hq_lim : Tendsto (fun i ↦ q.1 (u i - f)) l (𝓝 (q.1 (f - f))) :=
    (((q.2 a).comp hsubMap).tendsto ⟨f, hf⟩).comp hsub_lim
  rw [sub_self, map_zero] at hq_lim
  exact hq_lim.eventually (gt_mem_nhds hε)

/-- Universal stagewise linear continuity criterion out of `LeftSupportedContDiff k`. -/
theorem continuous_linearMap_of_stagewise {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [PolynormableSpace ℂ Y] (L : LeftSupportedContDiff k →ₗ[ℂ] Y)
    (h : ∀ a : ℝ, Continuous[TopologicalSpace.induced
      (fun f : {f : LeftSupportedContDiff k // ∀ x < a, f x = 0} ↦ f.1.toContDiffSpace)
      inferInstance, inferInstance] (fun f ↦ L f.1)) :
    Continuous L := by
  rw [(PolynormableSpace.withSeminorms ℂ Y).continuous_iff_continuous_comp L]
  intro r
  refine (withSeminorms k).continuous_seminorm ⟨r.1.comp L, fun a ↦ ?_⟩
  let tStage : TopologicalSpace {f : LeftSupportedContDiff k // ∀ x < a, f x = 0} :=
    TopologicalSpace.induced (fun f ↦ f.1.toContDiffSpace) inferInstance
  change Continuous[tStage, inferInstance] (r.1 ∘ fun f ↦ L f.1)
  exact (r.2).comp (h a)

private theorem contDiffSpaceMemLp {k : ℕ} {p : ℝ≥0∞} (u : ContDiffSpace k)
    (K : Compacts ℝ) : MemLp (fun x : ℝ ↦ u x) p (volume.restrict (K : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
    ⟨by simpa using K.isCompact.measure_lt_top⟩
  rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
  · simp [hK]
  · obtain ⟨x₀, _, hmax⟩ := K.isCompact.exists_isMaxOn hK u.contDiff.continuous.norm.continuousOn
    exact MemLp.of_bound u.contDiff.continuous.aestronglyMeasurable ‖u x₀‖
      (ae_restrict_of_forall_mem K.isCompact.measurableSet fun x hx ↦ hmax hx)

private def contDiffToLocallyLpLM (k : ℕ) (p : ℝ≥0∞) : ContDiffSpace k →ₗ[ℂ] LocallyLp p where
  toFun u := LocallyLp.ofMemLp (fun x : ℝ ↦ u x) (contDiffSpaceMemLp u)
  map_add' u v := LocallyLp.ext (by
    filter_upwards [LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp (u + v)),
      LocallyLp.coeFn_add (LocallyLp.ofMemLp _ (contDiffSpaceMemLp u))
        (LocallyLp.ofMemLp _ (contDiffSpaceMemLp v)),
      LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp u),
      LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp v)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl)
  map_smul' c u := LocallyLp.ext (by
    simp only [RingHom.id_apply]
    filter_upwards [LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp (c • u)),
      LocallyLp.coeFn_smul c (LocallyLp.ofMemLp _ (contDiffSpaceMemLp u)),
      LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp u)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl)

private def toLeftSupportedLocallyLpLM (k : ℕ) (p : ℝ≥0∞) :
    LeftSupportedContDiff k →ₗ[ℂ] LeftSupportedLocallyLp p where
  toFun g := ⟨contDiffToLocallyLpLM k p g.toContDiffSpace, by
    obtain ⟨a, ha⟩ := g.eq_zero_of_lt
    refine ⟨a, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _
        (contDiffSpaceMemLp g.toContDiffSpace)),
      ae_restrict_of_forall_mem measurableSet_Iio ha] with x h1 h2
    exact h1.trans h2⟩
  map_add' g₁ g₂ := LeftSupportedLocallyLp.ext (by
    change ((contDiffToLocallyLpLM k p (g₁ + g₂).toContDiffSpace : LocallyLp p) : ℝ → ℂ) =ᵐ[volume]
      (contDiffToLocallyLpLM k p g₁.toContDiffSpace + contDiffToLocallyLpLM k p g₂.toContDiffSpace :
        LocallyLp p)
    rw [← map_add]; rfl)
  map_smul' c g := LeftSupportedLocallyLp.ext (by
    simp only [RingHom.id_apply]
    change ((contDiffToLocallyLpLM k p (c • g).toContDiffSpace : LocallyLp p) : ℝ → ℂ) =ᵐ[volume]
      (c • contDiffToLocallyLpLM k p g.toContDiffSpace : LocallyLp p)
    rw [← map_smul]; rfl)

/-- Canonical continuous `ℂ`-linear embedding `LeftSupportedContDiff k →L[ℂ]
LeftSupportedLocallyLp p` ($1 \le p \le \infty$). -/
def toLeftSupportedLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftSupportedContDiff k →L[ℂ] LeftSupportedLocallyLp p where
  toLinearMap := toLeftSupportedLocallyLpLM k p
  cont := continuous_linearMap_of_stagewise k (toLeftSupportedLocallyLpLM k p) fun a ↦ by
    let subIn := {g : LeftSupportedContDiff k // ∀ x < a, g x = 0}
    let tIn : TopologicalSpace subIn :=
      TopologicalSpace.induced (fun g : subIn ↦ g.1.toContDiffSpace) inferInstance
    rw [continuous_iff_continuousAt]; intro f₀
    change Tendsto (fun g : subIn ↦ toLeftSupportedLocallyLpLM k p g.1) (@nhds subIn tIn f₀)
      (𝓝 (toLeftSupportedLocallyLpLM k p f₀.1))
    have ha_mem : ∀ g : subIn,
        ((toLeftSupportedLocallyLpLM k p g.1 : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[
          volume.restrict (Iio a)] 0 := fun g ↦ by
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _
          (contDiffSpaceMemLp g.1.toContDiffSpace)),
        ae_restrict_of_forall_mem measurableSet_Iio g.2] with x h1 h2
      exact h1.trans h2
    refine LeftSupportedLocallyLp.tendsto_of_threshold p a ha_mem (ha_mem f₀) ?_
    have htoLoc : Continuous (contDiffToLocallyLpLM k p) := by
      rw [(LocallyLp.withSeminorms_compactSeminorm p).continuous_iff_continuous_comp
        (contDiffToLocallyLpLM k p)]
      intro K
      let C : ℝ := (volume (K : Set ℝ)).toReal ^ p.toReal⁻¹
      have hbound_K : ∀ u : ContDiffSpace k,
          LocallyLp.compactSeminorm p K (contDiffToLocallyLpLM k p u) ≤
            C * ContDiffSpace.compactSeminorm k K u := by
        intro u
        rw [LocallyLp.compactSeminorm_apply]
        change (eLpNorm (LocallyLp.ofMemLp (fun x : ℝ ↦ u x) (contDiffSpaceMemLp u) : ℝ → ℂ) p
          (volume.restrict (K : Set ℝ))).toReal ≤ C * ContDiffSpace.compactSeminorm k K u
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _ (contDiffSpaceMemLp u)))]
        have hle := eLpNorm_le_of_ae_bound (p := p) (μ := volume.restrict (K : Set ℝ))
          u.contDiff.continuous.aestronglyMeasurable
          (ae_restrict_of_forall_mem K.isCompact.measurableSet fun x hx ↦ by
            simpa using ContDiffSpace.norm_iteratedDeriv_le_compactSeminorm
              K u (Nat.zero_le k) hx)
        calc (eLpNorm (u : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal
            ≤ ((volume.restrict (K : Set ℝ) univ) ^ p.toReal⁻¹ *
                ENNReal.ofReal (ContDiffSpace.compactSeminorm k K u)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top
                (ENNReal.rpow_ne_top_of_nonneg (by positivity)
                  (by simpa using K.isCompact.measure_lt_top.ne)) ENNReal.ofReal_ne_top) hle
          _ = C * ContDiffSpace.compactSeminorm k K u := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (apply_nonneg _ _),
                Measure.restrict_apply_univ, ← ENNReal.toReal_rpow]
      let sem := (LocallyLp.compactSeminorm p K).comp (contDiffToLocallyLpLM k p)
      have h0 : Tendsto (fun u : ContDiffSpace k ↦ C * ContDiffSpace.compactSeminorm k K u)
          (𝓝 0) (𝓝 (C * ContDiffSpace.compactSeminorm k K 0)) :=
        (((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm K).tendsto
          0).const_mul C
      rw [map_zero, mul_zero] at h0
      exact sem.continuous_of_continuousAt_zero (by
        change Tendsto sem (𝓝 0) (𝓝 (sem 0)); rw [map_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun u ↦ apply_nonneg sem u) hbound_K)
    have hdom : Continuous[tIn, inferInstance] (fun g : subIn ↦ g.1.toContDiffSpace) :=
      continuous_induced_dom
    exact ((htoLoc.comp hdom).tendsto f₀)

/-- The canonical embedding `LeftSupportedContDiff k →L[ℂ] LeftSupportedLocallyLp p` preserves
functions almost everywhere. -/
theorem coeFn_toLeftSupportedLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : LeftSupportedContDiff k) :
    (toLeftSupportedLocallyLp k p f : ℝ → ℂ) =ᵐ[volume] f :=
  LocallyLp.coeFn_ofMemLp (fun x : ℝ ↦ f x) (contDiffSpaceMemLp f.toContDiffSpace)

end Topology

end LeftSupportedContDiff

end Papers.arxiv_2608_00021

end
