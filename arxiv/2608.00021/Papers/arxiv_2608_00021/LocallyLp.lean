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

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Locally $L^p$ Space on the Real Line

This module constructs the Fréchet space $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$ for
$1 \le p \le \infty$ (`Papers.«arxiv-2608.00021».LocallyLp`), formalizing the local $L^p$
preliminaries in *Unique axiomatisation of fractional integral operators on the real line* by
Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`, Section 2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.00021».LocallyLp`: equivalence classes of measurable functions
  $\mathbb{R} \to \mathbb{C}$ modulo Lebesgue-almost-everywhere equality that belong to $L^p(K)$ on
  every compact $K \subseteq \mathbb{R}$.
- `Papers.«arxiv-2608.00021».LocallyLp.compactSeminorm`,
  `Papers.«arxiv-2608.00021».LocallyLp.exhaustionSeminorm`: $L^p(K)$ and $L^p([-n, n])$ seminorm
  families.
- `Papers.«arxiv-2608.00021».LocallyLp.withSeminorms_exhaustionSeminorm`,
  `Papers.«arxiv-2608.00021».LocallyLp.withSeminorms_compactSeminorm`: `WithSeminorms` topology
  characterizations.
- `Papers.«arxiv-2608.00021».LocallyLp.instT2Space`,
  `Papers.«arxiv-2608.00021».LocallyLp.instMetrizableSpace`,
  `Papers.«arxiv-2608.00021».LocallyLp.instCompleteSpace`: Hausdorff separation, metrizability, and
  completeness of $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$.

## Source correspondence

- `arXiv:2608.00021v1`, Section 2 (`\label{Sec:prelim}`, Fréchet spaces
  $L^p_{\mathrm{loc}}(\mathbb{R})$): `LocallyLp`, `LocallyLp.compactSeminorm`,
  `LocallyLp.withSeminorms_compactSeminorm`, `LocallyLp.instT2Space`,
  `LocallyLp.instCompleteSpace`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

/-- The space $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$ of Lebesgue-almost-everywhere
equivalence classes of measurable functions $f : \mathbb{R} \to \mathbb{C}$ whose restriction to
every compact subset $K \subseteq \mathbb{R}$ belongs to $L^p(K)$. -/
def LocallyLp (p : ℝ≥0∞) : Type :=
  {f : ℝ →ₘ[volume] ℂ // ∀ K : Compacts ℝ, MemLp f p (volume.restrict (K : Set ℝ))}

namespace LocallyLp

section Algebra

variable {p : ℝ≥0∞}

/-- Coercion from `LocallyLp p` to a measurable representative
$\mathbb{R} \to \mathbb{C}$. -/
instance instCoeFun : CoeFun (LocallyLp p) (fun _ ↦ ℝ → ℂ) := ⟨fun f ↦ (f.1 : ℝ → ℂ)⟩

@[ext]
theorem ext {f g : LocallyLp p} (h : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ)) : f = g :=
  Subtype.ext (AEEqFun.ext h)

/-- Membership in $L^p(K)$ for any element of `LocallyLp p` and compact
$K \subseteq \mathbb{R}$. -/
theorem memLp_compact (f : LocallyLp p) (K : Compacts ℝ) :
    MemLp f p (volume.restrict (K : Set ℝ)) := f.2 K

/-- Additive commutative group structure on `LocallyLp p`. -/
instance instAddCommGroup : AddCommGroup (LocallyLp p) where
  zero := ⟨0, fun K ↦ (MemLp.zero (ε := ℂ) (p := p) (μ := volume.restrict (K : Set ℝ))).ae_eq
    (ae_restrict_of_ae (AEEqFun.coeFn_zero (μ := volume) (β := ℂ)).symm)⟩
  add f g := ⟨f.1 + g.1, fun K ↦
    ((f.2 K).add (g.2 K)).ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_add f.1 g.1).symm)⟩
  neg f := ⟨-f.1, fun K ↦ (f.2 K).neg.ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_neg f.1).symm)⟩
  sub f g := ⟨f.1 - g.1, fun K ↦
    ((f.2 K).sub (g.2 K)).ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_sub f.1 g.1).symm)⟩
  nsmul n f := ⟨n • f.1, fun K ↦ by
    have h : ((n • f.1 : ℝ →ₘ[volume] ℂ) : ℝ → ℂ) =ᵐ[volume] (n : ℂ) • (f.1 : ℝ → ℂ) := by
      simpa [Nat.cast_smul_eq_nsmul ℂ] using AEEqFun.coeFn_smul (n : ℂ) f.1
    exact ((f.2 K).const_smul (n : ℂ)).ae_eq (ae_restrict_of_ae h.symm)⟩
  zsmul n f := ⟨n • f.1, fun K ↦ by
    have h : ((n • f.1 : ℝ →ₘ[volume] ℂ) : ℝ → ℂ) =ᵐ[volume] (n : ℂ) • (f.1 : ℝ → ℂ) := by
      simpa [Int.cast_smul_eq_zsmul ℂ] using AEEqFun.coeFn_smul (n : ℂ) f.1
    exact ((f.2 K).const_smul (n : ℂ)).ae_eq (ae_restrict_of_ae h.symm)⟩
  add_assoc f g h := Subtype.ext (add_assoc f.1 g.1 h.1)
  zero_add f := Subtype.ext (zero_add f.1)
  add_zero f := Subtype.ext (add_zero f.1)
  neg_add_cancel f := Subtype.ext (neg_add_cancel f.1)
  add_comm f g := Subtype.ext (add_comm f.1 g.1)
  sub_eq_add_neg f g := Subtype.ext (sub_eq_add_neg f.1 g.1)
  nsmul_zero f := Subtype.ext (zero_smul ℕ f.1)
  nsmul_succ n f := Subtype.ext (succ_nsmul f.1 n)
  zsmul_zero' f := Subtype.ext (zero_smul ℤ f.1)
  zsmul_succ' n f := Subtype.ext (SubNegMonoid.zsmul_succ' n f.1)
  zsmul_neg' n f := Subtype.ext (SubNegMonoid.zsmul_neg' n f.1)

/-- Complex vector space structure on `LocallyLp p`. -/
instance instModuleComplex : Module ℂ (LocallyLp p) where
  smul c f := ⟨c • f.1, fun K ↦
    ((f.2 K).const_smul c).ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_smul c f.1).symm)⟩
  one_smul f := Subtype.ext (one_smul ℂ f.1)
  mul_smul c d f := Subtype.ext (mul_smul c d f.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c f g := Subtype.ext (smul_add c f.1 g.1)
  add_smul c d f := Subtype.ext (add_smul c d f.1)
  zero_smul f := Subtype.ext (zero_smul ℂ f.1)

/-- Real vector space structure on `LocallyLp p`. -/
instance instModuleReal : Module ℝ (LocallyLp p) :=
  Module.compHom (LocallyLp p) (algebraMap ℝ ℂ)

/-- Scalar tower `IsScalarTower ℝ ℂ (LocallyLp p)`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LocallyLp p) where
  smul_assoc r c f := Subtype.ext (by
    change (algebraMap ℝ ℂ r * c) • f.1 = algebraMap ℝ ℂ r • (c • f.1); rw [mul_smul])

@[simp] lemma val_zero : (0 : LocallyLp p).1 = 0 := rfl
@[simp] lemma val_add (f g : LocallyLp p) : (f + g).1 = f.1 + g.1 := rfl
@[simp] lemma val_neg (f : LocallyLp p) : (-f).1 = -f.1 := rfl
@[simp] lemma val_sub (f g : LocallyLp p) : (f - g).1 = f.1 - g.1 := rfl
@[simp] lemma val_smul (c : ℂ) (f : LocallyLp p) : (c • f).1 = c • f.1 := rfl

theorem coeFn_zero : ((0 : LocallyLp p) : ℝ → ℂ) =ᵐ[volume] 0 := AEEqFun.coeFn_zero
theorem coeFn_add (f g : LocallyLp p) : ((f + g : LocallyLp p) : ℝ → ℂ) =ᵐ[volume] f + g :=
  AEEqFun.coeFn_add f.1 g.1
theorem coeFn_neg (f : LocallyLp p) : ((-f : LocallyLp p) : ℝ → ℂ) =ᵐ[volume] -f :=
  AEEqFun.coeFn_neg f.1
theorem coeFn_sub (f g : LocallyLp p) : ((f - g : LocallyLp p) : ℝ → ℂ) =ᵐ[volume] f - g :=
  AEEqFun.coeFn_sub f.1 g.1
theorem coeFn_smul (c : ℂ) (f : LocallyLp p) :
    ((c • f : LocallyLp p) : ℝ → ℂ) =ᵐ[volume] c • (f : ℝ → ℂ) := AEEqFun.coeFn_smul c f.1

/-- Bundled compact exhaustion $K_n = [-n, n] \subseteq \mathbb{R}$. -/
def exhaustionCompacts (n : ℕ) : Compacts ℝ := ⟨Icc (-(n : ℝ)) n, isCompact_Icc⟩

lemma exhaustionCompacts_def (n : ℕ) :
    exhaustionCompacts n = ⟨Icc (-(n : ℝ)) n, isCompact_Icc⟩ := rfl

@[simp, grind =]
lemma coe_exhaustionCompacts (n : ℕ) :
    (exhaustionCompacts n : Set ℝ) = Icc (-(n : ℝ)) n := rfl

private lemma iUnion_exhaustionCompacts :
    (⋃ n : ℕ, (exhaustionCompacts n : Set ℝ)) = univ := by
  ext x
  simp only [mem_iUnion, coe_exhaustionCompacts, mem_Icc, mem_univ, iff_true]
  exact ⟨⌈|x|⌉₊, neg_le_of_abs_le (Nat.le_ceil |x|), le_of_abs_le (Nat.le_ceil |x|)⟩

private lemma exists_subset_exhaustionCompacts (K : Compacts ℝ) :
    ∃ n : ℕ, (K : Set ℝ) ⊆ exhaustionCompacts n := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  refine ⟨⌈max R 0⌉₊, fun x hx ↦ ?_⟩
  have hxR : |x| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR hx
  exact abs_le.mp ((hxR.trans (le_max_left R 0)).trans (Nat.le_ceil (max R 0)))

/-- Construct an element of `LocallyLp p` from a function
$f : \mathbb{R} \to \mathbb{C}$ that belongs to $L^p(K)$ on every compact subset
$K \subseteq \mathbb{R}$. -/
def ofMemLp (f : ℝ → ℂ) (hf : ∀ K : Compacts ℝ, MemLp f p (volume.restrict (K : Set ℝ))) :
    LocallyLp p :=
  have hmeas : AEStronglyMeasurable f volume := by
    rw [← Measure.restrict_univ (μ := volume), ← iUnion_exhaustionCompacts,
      aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hf (exhaustionCompacts n)).aestronglyMeasurable
  ⟨AEEqFun.mk f hmeas, fun K ↦
    (hf K).ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_mk f hmeas).symm)⟩

theorem coeFn_ofMemLp (f : ℝ → ℂ)
    (hf : ∀ K : Compacts ℝ, MemLp f p (volume.restrict (K : Set ℝ))) :
    (ofMemLp f hf : ℝ → ℂ) =ᵐ[volume] f := AEEqFun.coeFn_mk f _

end Algebra

section SeminormsAndFrechet

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The compact-subset $L^p$ seminorm $q_K(f) = \|f\|_{L^p(K)}$ on
`LocallyLp p`. -/
def compactSeminorm (K : Compacts ℝ) : Seminorm ℂ (LocallyLp p) where
  toFun f := (eLpNorm f.1 p (volume.restrict (K : Set ℝ))).toReal
  map_zero' := by
    rw [val_zero, eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_zero (μ := volume) (β := ℂ))),
      eLpNorm_zero, ENNReal.toReal_zero]
  add_le' f g := by
    change (eLpNorm ((f + g : LocallyLp p) : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal ≤
      (eLpNorm (f : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal +
        (eLpNorm (g : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (coeFn_add f g)),
      toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm]
    exact lpNorm_add_le (f.2 K) Fact.out
  neg' f := by
    rw [val_neg, eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_neg f.1)), eLpNorm_neg]
  smul' c f := by
    change (eLpNorm ((c • f : LocallyLp p) : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal =
      ‖c‖ * (eLpNorm (f : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (coeFn_smul c f)),
      eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

lemma compactSeminorm_def (K : Compacts ℝ) (f : LocallyLp p) :
    compactSeminorm p K f = (eLpNorm f.1 p (volume.restrict (K : Set ℝ))).toReal := rfl

@[simp, grind =]
theorem compactSeminorm_apply (K : Compacts ℝ) (f : LocallyLp p) :
    compactSeminorm p K f = (eLpNorm (f : ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal := rfl

/-- Monotonicity of `LocallyLp.compactSeminorm` in the compact set $K$. -/
theorem compactSeminorm_mono {K₁ K₂ : Compacts ℝ} (hK : (K₁ : Set ℝ) ⊆ K₂) (f : LocallyLp p) :
    compactSeminorm p K₁ f ≤ compactSeminorm p K₂ f :=
  ENNReal.toReal_mono (f.2 K₂).eLpNorm_ne_top
    (eLpNorm_mono_measure (f : ℝ → ℂ) (Measure.restrict_mono hK le_rfl))

/-- For finite exponent $1 \le p < \infty$, the compact seminorm equals
$\left(\int_K \|f(x)\|^p\,\mathrm{d}x\right)^{1/p}$. -/
theorem compactSeminorm_eq_rpow_integral (hp : p ≠ ⊤) (K : Compacts ℝ) (f : LocallyLp p) :
    compactSeminorm p K f = (∫ x in (K : Set ℝ), ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  rw [compactSeminorm_apply, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (f.2 K).aestronglyMeasurable, one_div]

/-- Countable exhaustion seminorms $q_n(f) = \|f\|_{L^p([-n, n])}$ on
`LocallyLp p`. -/
def exhaustionSeminorm : SeminormFamily ℂ (LocallyLp p) ℕ :=
  fun n ↦ compactSeminorm p (exhaustionCompacts n)

lemma exhaustionSeminorm_def (n : ℕ) :
    exhaustionSeminorm p n = compactSeminorm p (exhaustionCompacts n) := rfl

@[simp, grind =]
theorem exhaustionSeminorm_apply (n : ℕ) (f : LocallyLp p) :
    exhaustionSeminorm p n f =
      (eLpNorm (f : ℝ → ℂ) p (volume.restrict (Icc (-(n : ℝ)) n))).toReal := rfl

/-- Every element of `LocallyLp p` ($1 \le p$) is locally Bochner-integrable on
$\mathbb{R}$. -/
theorem locallyIntegrable (f : LocallyLp p) :
    LocallyIntegrable (f : ℝ → ℂ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_one_iff_integrable.mp ((f.2 ⟨K, hK⟩).mono_exponent Fact.out)

/-- Uniform (and hence topological) space structure on `LocallyLp p` induced by the
countable family of seminorms on $[-n, n]$. -/
instance instUniformSpace : UniformSpace (LocallyLp p) :=
  (exhaustionSeminorm p).addGroupFilterBasis.uniformSpace

/-- Uniform (and hence topological) additive group structure on `LocallyLp p`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (LocallyLp p) :=
  (exhaustionSeminorm p).addGroupFilterBasis.isUniformAddGroup

/-- The topology of `LocallyLp p` is generated by the countable exhaustion seminorm
family `exhaustionSeminorm p`. -/
theorem withSeminorms_exhaustionSeminorm : WithSeminorms (exhaustionSeminorm p) := ⟨rfl⟩

/-- The topology of `LocallyLp p` coincides with the topology generated by all
compact-set seminorms `compactSeminorm p K` ($K \subseteq \mathbb{R}$ compact). -/
theorem withSeminorms_compactSeminorm :
    WithSeminorms (compactSeminorm p : SeminormFamily ℂ (LocallyLp p) (Compacts ℝ)) := by
  refine (withSeminorms_exhaustionSeminorm p).congr ?_ ?_
  · intro K
    obtain ⟨n, hn⟩ := exists_subset_exhaustionCompacts K
    exact ⟨{n}, 1, fun f ↦ by simpa using compactSeminorm_mono p hn f⟩
  · exact fun n ↦ ⟨{exhaustionCompacts n}, 1, fun f ↦ by simp [exhaustionSeminorm_def]⟩

/-- Continuous $\mathbb{C}$-scalar multiplication on `LocallyLp p`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (LocallyLp p) :=
  (withSeminorms_exhaustionSeminorm p).continuousSMul

/-- Continuous $\mathbb{R}$-scalar multiplication on `LocallyLp p`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LocallyLp p) where
  continuous_smul := by
    have heq : (fun q : ℝ × LocallyLp p ↦ q.1 • q.2) = fun q ↦ (q.1 : ℂ) • q.2 := by
      ext1 q; apply Subtype.ext
      change (algebraMap ℝ ℂ q.1) • q.2.1 = (q.1 : ℂ) • q.2.1; rfl
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `LocallyLp p` is a polynormable $\mathbb{C}$-module. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (LocallyLp p) :=
  (withSeminorms_exhaustionSeminorm p).toPolynormableSpace

/-- `LocallyLp p` is a locally convex real topological vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (LocallyLp p) :=
  (withSeminorms_exhaustionSeminorm p).toLocallyConvexSpace

/-- First-countability of `LocallyLp p`. -/
instance instFirstCountableTopology : FirstCountableTopology (LocallyLp p) :=
  (withSeminorms_exhaustionSeminorm p).firstCountableTopology

/-- Countably generated uniformity on `LocallyLp p`. -/
instance instIsCountablyGeneratedUniformity : (𝓤 (LocallyLp p)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

/-- If every exhaustion seminorm $q_{[-n, n]}(f)$ vanishes, then $f = 0$ in
`LocallyLp p`. -/
theorem eq_zero_of_forall_exhaustionSeminorm_eq_zero {f : LocallyLp p}
    (hf : ∀ n : ℕ, exhaustionSeminorm p n f = 0) : f = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (⋃ n : ℕ, (exhaustionCompacts n : Set ℝ))] 0 := by
    rw [EventuallyEq, ae_restrict_iUnion_iff]
    exact fun n ↦ (lpNorm_eq_zero (f.2 (exhaustionCompacts n)) hp0).mp (hf n)
  rw [iUnion_exhaustionCompacts, Measure.restrict_univ] at hae
  exact ext (hae.trans (coeFn_zero (p := p)).symm)

/-- Hausdorff separation (`T2Space`) on `LocallyLp p`. -/
instance instT2Space : T2Space (LocallyLp p) := by
  have : T1Space (LocallyLp p) :=
    (withSeminorms_exhaustionSeminorm p).T1_of_separating fun f hf ↦ by
      by_contra! hall
      exact hf (eq_zero_of_forall_exhaustionSeminorm_eq_zero p hall)
  infer_instance

/-- Metrizability of `LocallyLp p`. -/
instance instMetrizableSpace : MetrizableSpace (LocallyLp p) := UniformSpace.metrizableSpace

private def restrictToLpCLM (K : Compacts ℝ) :
    LocallyLp p →L[ℂ] Lp ℂ p (volume.restrict (K : Set ℝ)) :=
  let lm : LocallyLp p →ₗ[ℂ] Lp ℂ p (volume.restrict (K : Set ℝ)) :=
    { toFun f := (f.2 K).toLp (f : ℝ → ℂ)
      map_add' f g := by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((f + g).2 K),
          Lp.coeFn_add ((f.2 K).toLp f) ((g.2 K).toLp g), MemLp.coeFn_toLp (f.2 K),
          MemLp.coeFn_toLp (g.2 K), ae_restrict_of_ae (coeFn_add f g)] with _ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5; rw [h1, h5, h2, h3, h4]
      map_smul' c f := by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((c • f).2 K), Lp.coeFn_smul c ((f.2 K).toLp f),
          MemLp.coeFn_toLp (f.2 K), ae_restrict_of_ae (coeFn_smul c f)] with _ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢; rw [h1, h4, h2, h3] }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_normedSpace_rng _ (withSeminorms_compactSeminorm p) lm
      ⟨{K}, 1, fun f ↦ by simp [lm, Lp.norm_toLp]⟩ }

/-- Completeness of `LocallyLp p`, completing its Fréchet space structure. -/
instance instCompleteSpace : CompleteSpace (LocallyLp p) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcau : ∀ n : ℕ, CauchySeq (fun m ↦ restrictToLpCLM p (exhaustionCompacts n) (u m)) :=
    fun n ↦ (restrictToLpCLM p (exhaustionCompacts n)).uniformContinuous.comp_cauchySeq hu
  choose g hg using fun n ↦ cauchySeq_tendsto_of_complete (hcau n)
  have hcoh : ∀ k m : ℕ, k ≤ m →
      (g k : ℝ → ℂ) =ᵐ[volume.restrict (exhaustionCompacts k : Set ℝ)] (g m : ℝ → ℂ) := by
    intro k m hkm
    have hsub : (exhaustionCompacts k : Set ℝ) ⊆ exhaustionCompacts m :=
      Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hkm)) (Nat.cast_le.mpr hkm)
    let μk := volume.restrict (exhaustionCompacts k : Set ℝ)
    let μm := volume.restrict (exhaustionCompacts m : Set ℝ)
    let resLM : Lp ℂ p μm →ₗ[ℂ] Lp ℂ p μk :=
      { toFun h := ((Lp.memLp h).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp h
        map_add' h₁ h₂ := by
          ext1
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (h₁ + h₂)).mono_measure
              (Measure.restrict_mono hsub le_rfl)),
            Lp.coeFn_add (((Lp.memLp h₁).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp h₁)
              (((Lp.memLp h₂).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp h₂),
            MemLp.coeFn_toLp ((Lp.memLp h₁).mono_measure (Measure.restrict_mono hsub le_rfl)),
            MemLp.coeFn_toLp ((Lp.memLp h₂).mono_measure (Measure.restrict_mono hsub le_rfl)),
            ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add h₁ h₂)] with _ a1 a2 a3 a4 a5
          simp only [Pi.add_apply] at a2 a5; rw [a1, a5, a2, a3, a4]
        map_smul' c h := by
          ext1
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • h)).mono_measure
              (Measure.restrict_mono hsub le_rfl)),
            Lp.coeFn_smul c
              (((Lp.memLp h).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp h),
            MemLp.coeFn_toLp ((Lp.memLp h).mono_measure (Measure.restrict_mono hsub le_rfl)),
            ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c h)] with _ a1 a2 a3 a4
          simp only [RingHom.id_apply, Pi.smul_apply] at a2 a4 ⊢; rw [a1, a4, a2, a3] }
    have hres_cont : Continuous resLM := AddMonoidHomClass.continuous_of_bound resLM 1 fun h ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      change (eLpNorm (((Lp.memLp h).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp h :
          ℝ → ℂ) p μk).toReal ≤ (eLpNorm (h : ℝ → ℂ) p μm).toReal
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    have hcomp : ∀ j : ℕ, resLM (restrictToLpCLM p (exhaustionCompacts m) (u j)) =
        restrictToLpCLM p (exhaustionCompacts k) (u j) := fun j ↦ by
      ext1
      let v : Lp ℂ p μm := restrictToLpCLM p (exhaustionCompacts m) (u j)
      have hv_ae : (v : ℝ → ℂ) =ᵐ[μm] (u j : ℝ → ℂ) :=
        MemLp.coeFn_toLp ((u j).2 (exhaustionCompacts m))
      have hv_mem : MemLp (v : ℝ → ℂ) p μk :=
        (Lp.memLp v).mono_measure (Measure.restrict_mono hsub le_rfl)
      have hw_mem : MemLp (u j : ℝ → ℂ) p μk := (u j).2 (exhaustionCompacts k)
      change (hv_mem.toLp (v : ℝ → ℂ) : ℝ → ℂ) =ᵐ[μk] (hw_mem.toLp (u j : ℝ → ℂ) : ℝ → ℂ)
      filter_upwards [MemLp.coeFn_toLp hv_mem,
        ae_restrict_of_ae_restrict_of_subset hsub hv_ae, MemLp.coeFn_toLp hw_mem] with _ a1 a2 a3
      exact a1.trans (a2.trans a3.symm)
    have hlim : Tendsto (fun j ↦ restrictToLpCLM p (exhaustionCompacts k) (u j))
        atTop (𝓝 (resLM (g m))) := by
      convert (hres_cont.tendsto (g m)).comp (hg m) using 1; ext1 j; exact (hcomp j).symm
    have heq : resLM (g m) = g k := tendsto_nhds_unique hlim (hg k)
    filter_upwards [MemLp.coeFn_toLp
      ((Lp.memLp (g m)).mono_measure (Measure.restrict_mono hsub le_rfl))] with x hx
    rw [← heq]; exact hx
  let gl : ℝ → ℂ := fun x ↦ (g ⌈|x|⌉₊ : ℝ → ℂ) x
  have hgl_ae : ∀ N : ℕ,
      gl =ᵐ[volume.restrict (exhaustionCompacts N : Set ℝ)] (g N : ℝ → ℂ) := fun N ↦ by
    have hall : ∀ᵐ x ∂volume, ∀ n ∈ Finset.range (N + 1),
        x ∈ (exhaustionCompacts n : Set ℝ) → (g n : ℝ → ℂ) x = (g N : ℝ → ℂ) x :=
      (eventually_all_finset (Finset.range (N + 1))).mpr fun n hn ↦
        (ae_restrict_iff' measurableSet_Icc).mp (hcoh n N (Finset.mem_range_succ_iff.mp hn))
    have hmeas : MeasurableSet (exhaustionCompacts N : Set ℝ) := measurableSet_Icc
    rw [EventuallyEq, ae_restrict_iff' hmeas]
    filter_upwards [hall] with x hx hxN
    exact hx ⌈|x|⌉₊ (Finset.mem_range_succ_iff.mpr (Nat.ceil_le.mpr (abs_le.mpr hxN)))
      (abs_le.mp (Nat.le_ceil |x|))
  have hgl_mem : ∀ K : Compacts ℝ, MemLp gl p (volume.restrict (K : Set ℝ)) := fun K ↦ by
    obtain ⟨N, hN⟩ := exists_subset_exhaustionCompacts K
    exact ((Lp.memLp (g N)).ae_eq (hgl_ae N).symm).mono_measure (Measure.restrict_mono hN le_rfl)
  let G : LocallyLp p := ofMemLp gl hgl_mem
  refine ⟨G, ((withSeminorms_exhaustionSeminorm p).tendsto_nhds u G).mpr fun N ε hε ↦ ?_⟩
  have hGN : restrictToLpCLM p (exhaustionCompacts N) G = g N := by
    ext1
    change (((G.2 (exhaustionCompacts N)).toLp (G : ℝ → ℂ) : ℝ → ℂ)) =ᵐ[volume.restrict _]
      (g N : ℝ → ℂ)
    filter_upwards [MemLp.coeFn_toLp (G.2 (exhaustionCompacts N)),
      ae_restrict_of_ae (coeFn_ofMemLp gl hgl_mem), hgl_ae N] with _ a1 a2 a3
    exact a1.trans (a2.trans a3)
  have hdist : ∀ m : ℕ, exhaustionSeminorm p N (u m - G) =
      ‖restrictToLpCLM p (exhaustionCompacts N) (u m) - g N‖ := fun m ↦ by
    rw [← hGN, ← map_sub]
    change compactSeminorm p (exhaustionCompacts N) (u m - G) =
      ‖((u m - G).2 (exhaustionCompacts N)).toLp ((u m - G : LocallyLp p) : ℝ → ℂ)‖
    rw [Lp.norm_toLp]; rfl
  simp_rw [hdist]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (hg N)).eventually (gt_mem_nhds hε)

end SeminormsAndFrechet

section TopFormulas

/-- For $p = \infty$, the compact seminorm equals the real part of the extended essential supremum
$\mathrm{ess\,sup}_{x \in K} \|f(x)\|_e$. -/
theorem compactSeminorm_top_eq_toReal_essSup (K : Compacts ℝ) (f : LocallyLp ⊤) :
    compactSeminorm ⊤ K f =
      (essSup (fun x ↦ ‖f x‖ₑ) (volume.restrict (K : Set ℝ))).toReal := by
  rw [compactSeminorm_apply, eLpNorm_exponent_top (f.2 K).aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]

/-- For $p = \infty$, the compact seminorm equals the real-valued essential supremum
$\mathrm{ess\,sup}_{x \in K} \|f(x)\|$. -/
theorem compactSeminorm_top_eq_essSup (K : Compacts ℝ) (f : LocallyLp ⊤) :
    compactSeminorm ⊤ K f = essSup (fun x ↦ ‖f x‖) (volume.restrict (K : Set ℝ)) := by
  rw [compactSeminorm_apply, toReal_eLpNorm, lpNorm_exponent_top_eq_essSup (f.2 K)]

end TopFormulas

end LocallyLp

end Papers.arxiv_2608_00021

end
