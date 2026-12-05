module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2605_23256.PluriharmonicProj
public import Papers.arxiv_2605_23256.PointEval

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Pluriharmonic Fock Spaces $\mathcal{PH}_\alpha^p(\mathbb{C}^n)$, Splitting, and Kernels

Formalization of $\mathcal{PH}_\alpha^p(\mathbb{C}^n)$ ($1 \le p < \infty$, $\alpha > 0$) and
the Hilbert space $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$ from `Pluriharmonic-Fock-spaces.tex`
(`arXiv:2605.23256`, Section 2 L106–131, Section 2.4 L465–471, Section 3.3 L569):
closedness in $L_\alpha^p$, `PluriharmonicFock α n` with `FunLike` API and `pluriharmonicProj`,
orthogonal splitting $\mathcal{PH}_\alpha^2 = M \oplus N$ (`holoSubmodule`,
`antiHoloZeroSubmodule`), separability, reproducing kernels `pluriharmonicKernel` ($K_{ph,\alpha}$)
and `normPluriharmonicKernel` ($k_{ph,\alpha}$), ONB expansion, dense spans, and weak vs.
compact-uniform convergence.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

/-! ### 1. Closedness of $\mathcal{F}_\alpha^p$ and $\mathcal{PH}_\alpha^p$ -/

section ClosedSubspaces

/-- `holomorphicFockSubmodule α p n` is closed in `Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)`.
-/
theorem isClosed_holomorphicFockSubmodule {α p : ℝ} (hα : 0 < α)
    [Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ) :
    IsClosed (holomorphicFockSubmodule α p n :
      Set (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n))) := by
  have : Fact (0 < α) := ⟨hα⟩
  let T := ContinuousLinearMap.id ℂ (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) -
    fockProjCLM α p n
  have hker : (holomorphicFockSubmodule α p n :
      Set (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n))) =
      (LinearMap.ker T.toLinearMap : Set _) := by
    ext u
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply, T, sub_eq_zero]
    exact ⟨fun hu ↦ (fockProjCLM_of_mem_holomorphicFockSubmodule α p n hu).symm,
      fun hu ↦ hu ▸ fockProjCLM_mem_holomorphicFockSubmodule α p n u⟩
  rw [hker]; exact T.isClosed_ker

/-- Subspace $\mathcal{PH}_\alpha^p(\mathbb{C}^n) \subseteq L_\alpha^p(\mathbb{C}^n)$ of classes
admitting a pluriharmonic representative. -/
@[expose] def pluriharmonicSubmodule (α p : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) where
  carrier := {u | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
    IsPluriharmonic f ∧ u =ᵐ[gaussianMeasure α p n] f}
  zero_mem' := ⟨0, isPluriharmonic_of_differentiable (differentiable_const (0 : ℂ)),
    (Lp.coeFn_zero ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

@[simp] theorem mem_pluriharmonicSubmodule_iff {α p : ℝ} {n : ℕ}
    {u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)} :
    u ∈ pluriharmonicSubmodule α p n ↔
      ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, IsPluriharmonic f ∧ u =ᵐ[gaussianMeasure α p n] f :=
  Iff.rfl

/-- `pluriharmonicSubmodule α p n` is closed in `Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)`.
-/
theorem isClosed_pluriharmonicSubmodule {α p : ℝ} (hα : 0 < α)
    [Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ) :
    IsClosed (pluriharmonicSubmodule α p n :
      Set (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n))) := by
  have : Fact (0 < α) := ⟨hα⟩
  let Φ : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n) →
      Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n) := fun u ↦ star (u - fockProjCLM α p n u)
  have hpre : (pluriharmonicSubmodule α p n :
      Set (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n))) =
      Φ ⁻¹' (holomorphicFockSubmodule α p n : Set _) := by
    ext u; simp only [SetLike.mem_coe, mem_preimage, mem_pluriharmonicSubmodule_iff,
      mem_holomorphicFockSubmodule_iff, Φ]
    refine ⟨fun ⟨f, hf, hae⟩ ↦ ?_, fun ⟨h, hh, hae⟩ ↦ ?_⟩
    · obtain ⟨g, h, hg, hh, hh0, hdec⟩ := exists_entire_decomp_of_isPluriharmonic hf
      refine ⟨h, hh, ?_⟩
      filter_upwards [Lp.coeFn_star (u - fockProjCLM α p n u), Lp.coeFn_sub u (fockProjCLM α p n u),
        hae, fockProjCLM_eq_of_isPluriharmonic α p n hg hh hh0 hdec hae] with z hs hsub h1 h2
      rw [Pi.star_apply] at hs; rw [Pi.sub_apply] at hsub
      rw [hs, hsub, h1, h2, hdec z, add_sub_cancel_left, Complex.star_def, Complex.conj_conj]
    · obtain ⟨g, hg, hproj⟩ :=
        mem_holomorphicFockSubmodule_iff.mp (fockProjCLM_mem_holomorphicFockSubmodule α p n u)
      refine ⟨fun z ↦ g z + conj (h z), isPluriharmonic_of_differentiable_add_conj hg hh, ?_⟩
      filter_upwards [Lp.coeFn_star (u - fockProjCLM α p n u),
        Lp.coeFn_sub u (fockProjCLM α p n u), hae, hproj] with z hs hsub h1 h2
      rw [Pi.star_apply] at hs; rw [Pi.sub_apply] at hsub
      have hconj : conj ((u z : ℂ) - (fockProjCLM α p n u : _ → _) z) = h z := by
        rw [← Complex.star_def, ← hsub, ← hs]; exact h1
      have hdiff : (u z : ℂ) - (fockProjCLM α p n u : _ → _) z = conj (h z) := by
        simpa using congrArg conj hconj
      linear_combination hdiff + h2
  rw [hpre]; exact (isClosed_holomorphicFockSubmodule hα n).preimage
    (continuous_star.comp (continuous_id.sub (fockProjCLM α p n).continuous))

/-- Hilbert submodule $\mathcal{PH}_\alpha^2(\mathbb{C}^n) \subseteq L_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def pluriharmonicL2Submodule (α : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianMeasure α 2 n)) where
  carrier := {u | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
    IsPluriharmonic f ∧ u =ᵐ[gaussianMeasure α 2 n] f}
  zero_mem' := ⟨0, isPluriharmonic_of_differentiable (differentiable_const (0 : ℂ)),
    (Lp.coeFn_zero ℂ 2 (gaussianMeasure α 2 n)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

@[simp] theorem mem_pluriharmonicL2Submodule_iff {α : ℝ} {n : ℕ}
    {u : Lp ℂ 2 (gaussianMeasure α 2 n)} :
    u ∈ pluriharmonicL2Submodule α n ↔
      ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, IsPluriharmonic f ∧ u =ᵐ[gaussianMeasure α 2 n] f :=
  Iff.rfl

/-- `pluriharmonicL2Submodule α n` is closed in `Lp ℂ 2 (gaussianMeasure α 2 n)` (`0 < α`). -/
theorem isClosed_pluriharmonicL2Submodule {α : ℝ} (hα : 0 < α) (n : ℕ) :
    IsClosed (pluriharmonicL2Submodule α n : Set (Lp ℂ 2 (gaussianMeasure α 2 n))) := by
  have haux : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = ENNReal.ofReal 2 →
      IsClosed {u : Lp ℂ q (gaussianMeasure α 2 n) |
        ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, IsPluriharmonic f ∧ u =ᵐ[gaussianMeasure α 2 n] f} := by
    rintro _ _ rfl; exact isClosed_pluriharmonicSubmodule hα n
  exact haux 2 (by norm_num)

end ClosedSubspaces

/-! ### 2. Hilbert Space `PluriharmonicFock α n` and Orthogonal Projection -/

/-- Pluriharmonic Fock Hilbert space $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def PluriharmonicFock (α : ℝ) (n : ℕ) : Type := ↥(pluriharmonicL2Submodule α n)

namespace PluriharmonicFock

instance instNormedAddCommGroup (α : ℝ) (n : ℕ) : NormedAddCommGroup (PluriharmonicFock α n) :=
  inferInstanceAs (NormedAddCommGroup ↥(pluriharmonicL2Submodule α n))
instance instInnerProductSpace (α : ℝ) (n : ℕ) : InnerProductSpace ℂ (PluriharmonicFock α n) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(pluriharmonicL2Submodule α n))
instance instCompleteSpace (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    CompleteSpace (PluriharmonicFock α n) :=
  (isClosed_pluriharmonicL2Submodule hα.out n).completeSpace_coe

/-- Embedding of `PluriharmonicFock α n` into `Lp ℂ 2 (gaussianMeasure α 2 n)`. -/
@[expose] def toLp {α : ℝ} {n : ℕ} (f : PluriharmonicFock α n) :
    Lp ℂ 2 (gaussianMeasure α 2 n) := f.1
theorem toLp_injective {α : ℝ} {n : ℕ} :
    Function.Injective (toLp (α := α) (n := n)) := fun _ _ h ↦ Subtype.ext h
@[simp] theorem toLp_zero (α : ℝ) (n : ℕ) : (0 : PluriharmonicFock α n).toLp = 0 := rfl
@[simp] theorem toLp_neg {α : ℝ} {n : ℕ} (f : PluriharmonicFock α n) : (-f).toLp = -f.toLp := rfl
@[simp] theorem norm_toLp {α : ℝ} {n : ℕ} (f : PluriharmonicFock α n) : ‖f.toLp‖ = ‖f‖ := rfl
@[simp] theorem toLp_add {α : ℝ} {n : ℕ} (f g : PluriharmonicFock α n) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_sub {α : ℝ} {n : ℕ} (f g : PluriharmonicFock α n) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul {α : ℝ} {n : ℕ} (c : ℂ) (f : PluriharmonicFock α n) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem inner_toLp {α : ℝ} {n : ℕ} (f g : PluriharmonicFock α n) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Linear isometry embedding `PluriharmonicFock α n` into `Lp ℂ 2 (gaussianMeasure α 2 n)`. -/
@[expose] def toLpₗᵢ (α : ℝ) (n : ℕ) :
    PluriharmonicFock α n →ₗᵢ[ℂ] Lp ℂ 2 (gaussianMeasure α 2 n) where
  toFun := toLp; map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl
@[simp] theorem toLpₗᵢ_apply {α : ℝ} {n : ℕ} (f : PluriharmonicFock α n) :
    toLpₗᵢ α n f = f.toLp := rfl

/-- Construct an element of `PluriharmonicFock α n` from a pluriharmonic `L²` function. -/
@[expose] def ofPluriharmonic {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) (hm : MemLp f 2 (gaussianMeasure α 2 n)) : PluriharmonicFock α n :=
  ⟨hm.toLp f, mem_pluriharmonicL2Submodule_iff.mpr ⟨f, hf, hm.coeFn_toLp⟩⟩
theorem ofPluriharmonic_def {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) (hm : MemLp f 2 (gaussianMeasure α 2 n)) :
    ofPluriharmonic hf hm =
      ⟨hm.toLp f, mem_pluriharmonicL2Submodule_iff.mpr ⟨f, hf, hm.coeFn_toLp⟩⟩ := rfl
@[simp] theorem toLp_ofPluriharmonic {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) (hm : MemLp f 2 (gaussianMeasure α 2 n)) :
    (ofPluriharmonic hf hm).toLp = hm.toLp f := rfl

instance instFunLike (α : ℝ) (n : ℕ) :
    FunLike (PluriharmonicFock α n) (EuclideanSpace ℂ (Fin n)) ℂ where
  coe f := (mem_pluriharmonicL2Submodule_iff.mp f.2).choose
  coe_injective f g hfg := toLp_injective <| Lp.ext <| by
    filter_upwards [(mem_pluriharmonicL2Submodule_iff.mp f.2).choose_spec.2,
      (mem_pluriharmonicL2Submodule_iff.mp g.2).choose_spec.2] with z hf hg
    have hz : (mem_pluriharmonicL2Submodule_iff.mp f.2).choose z =
        (mem_pluriharmonicL2Submodule_iff.mp g.2).choose z := congrFun hfg z
    change (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) z = (g.1 : EuclideanSpace ℂ (Fin n) → ℂ) z
    rw [hf, hg, hz]

section FunLikeAPI
variable {α : ℝ} {n : ℕ}
@[ext] theorem ext {f g : PluriharmonicFock α n} (h : ∀ z, f z = g z) : f = g := DFunLike.ext f g h
theorem isPluriharmonic (f : PluriharmonicFock α n) :
    IsPluriharmonic (f : EuclideanSpace ℂ (Fin n) → ℂ) :=
  (mem_pluriharmonicL2Submodule_iff.mp f.2).choose_spec.1
@[fun_prop] theorem continuous (f : PluriharmonicFock α n) :
    Continuous (f : EuclideanSpace ℂ (Fin n) → ℂ) := (isPluriharmonic f).continuous
theorem harmonicOnNhd (f : PluriharmonicFock α n) :
    HarmonicOnNhd (f : EuclideanSpace ℂ (Fin n) → ℂ) univ := (isPluriharmonic f).harmonicOnNhd
theorem coeFn_ae_eq (f : PluriharmonicFock α n) :
    f.toLp =ᵐ[gaussianMeasure α 2 n] (f : EuclideanSpace ℂ (Fin n) → ℂ) :=
  (mem_pluriharmonicL2Submodule_iff.mp f.2).choose_spec.2
theorem memLp (f : PluriharmonicFock α n) :
    MemLp (f : EuclideanSpace ℂ (Fin n) → ℂ) 2 (gaussianMeasure α 2 n) :=
  (Lp.memLp f.toLp).ae_eq (coeFn_ae_eq f)

theorem inner_eq_integral (f g : PluriharmonicFock α n) :
    ⟪f, g⟫_ℂ = ∫ z, conj (f z) * g z ∂gaussianMeasure α 2 n := by
  rw [← inner_toLp, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(f.toLp : _ → _) z, (g.toLp : _ → _) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

theorem norm_sq_eq_integral (f : PluriharmonicFock α n) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂gaussianMeasure α 2 n := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp)]
  refine integral_congr_ae ?_; filter_upwards [coeFn_ae_eq f] with z hz
  change RCLike.re ⟪(f.toLp : _ → _) z, (f.toLp : _ → _) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast

section PosAlpha
variable [hα : Fact (0 < α)]
theorem eq_of_ae_eq (f : PluriharmonicFock α n) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : IsPluriharmonic g) (hu : f.toLp =ᵐ[gaussianMeasure α 2 n] g) :
    (f : EuclideanSpace ℂ (Fin n) → ℂ) = g :=
  have := isOpenPosMeasure_gaussianMeasure hα.out two_pos n
  Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous
@[simp] theorem ofPluriharmonic_apply {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsPluriharmonic f) (hm : MemLp f 2 (gaussianMeasure α 2 n))
    (z : EuclideanSpace ℂ (Fin n)) : ofPluriharmonic hf hm z = f z :=
  congrFun (eq_of_ae_eq _ hf (by rw [toLp_ofPluriharmonic]; exact hm.coeFn_toLp)) z
@[simp] theorem zero_apply (z : EuclideanSpace ℂ (Fin n)) : (0 : PluriharmonicFock α n) z = 0 :=
  congrFun (eq_of_ae_eq 0 (isPluriharmonic_of_differentiable (differentiable_const (0 : ℂ)))
    (by rw [toLp_zero]; exact (Lp.coeFn_zero ℂ 2 _).trans (ae_of_all _ fun _ ↦ rfl))) z
@[simp] theorem neg_apply (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (-f) z = -f z := congrFun (eq_of_ae_eq (-f) f.isPluriharmonic.neg
  (by rw [toLp_neg]; exact (Lp.coeFn_neg f.toLp).trans f.coeFn_ae_eq.neg)) z
@[simp] theorem add_apply (f g : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (f + g) z = f z + g z := congrFun (eq_of_ae_eq (f + g) (f.isPluriharmonic.add g.isPluriharmonic)
  (by rw [toLp_add]; exact (Lp.coeFn_add _ _).trans (f.coeFn_ae_eq.add g.coeFn_ae_eq))) z
@[simp] theorem sub_apply (f g : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (f - g) z = f z - g z := congrFun (eq_of_ae_eq (f - g) (f.isPluriharmonic.sub g.isPluriharmonic)
  (by rw [toLp_sub]; exact (Lp.coeFn_sub _ _).trans (f.coeFn_ae_eq.sub g.coeFn_ae_eq))) z
@[simp] theorem smul_apply (c : ℂ) (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (c • f) z = c * f z := congrFun (eq_of_ae_eq (c • f) (f.isPluriharmonic.smul c)
  (by rw [toLp_smul]; exact (Lp.coeFn_smul c _).trans (f.coeFn_ae_eq.const_smul c))) z
end PosAlpha
end FunLikeAPI
end PluriharmonicFock

instance instHasOrthogonalProjectionPluriharmonicL2Submodule (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (pluriharmonicL2Submodule α n).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ (pluriharmonicL2Submodule α n)
    (isClosed_pluriharmonicL2Submodule Fact.out n).completeSpace_coe

/-- Orthogonal projection $P^{ph}_\alpha : L_\alpha^2(\mathbb{C}^n) \to
\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def pluriharmonicProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    Lp ℂ 2 (gaussianMeasure α 2 n) →L[ℂ] PluriharmonicFock α n :=
  (pluriharmonicL2Submodule α n).orthogonalProjectionOnto
theorem pluriharmonicProj_def (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    pluriharmonicProj α n = (pluriharmonicL2Submodule α n).orthogonalProjectionOnto := rfl
theorem inner_pluriharmonicProj_right {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) (u : Lp ℂ 2 (gaussianMeasure α 2 n)) :
    ⟪f, pluriharmonicProj α n u⟫_ℂ = ⟪f.toLp, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left f u
@[simp] theorem pluriharmonicProj_toLp {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) : pluriharmonicProj α n f.toLp = f :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f

/-! ### 3. Orthogonal Splitting $\mathcal{PH}_\alpha^2 = M \oplus N$ and Separability -/

section OrthogonalSplitting

/-- Holomorphic subspace $M = \mathcal{F}_\alpha^2(\mathbb{C}^n) \subseteq
\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def holoSubmodule (α : ℝ) (n : ℕ) : Submodule ℂ (PluriharmonicFock α n) where
  carrier := {f | ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
    Differentiable ℂ g ∧ f.toLp =ᵐ[gaussianMeasure α 2 n] g}
  zero_mem' := ⟨0, differentiable_const 0,
    (Lp.coeFn_zero ℂ 2 (gaussianMeasure α 2 n)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨g₁, hg₁, hu⟩ ⟨g₂, hg₂, hv⟩ ↦
    ⟨g₁ + g₂, hg₁.add hg₂, (Lp.coeFn_add u.toLp v.toLp).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨g, hg, hu⟩ ↦
    ⟨c • g, hg.const_smul c, (Lp.coeFn_smul c u.toLp).trans (hu.const_smul c)⟩

@[simp] theorem mem_holoSubmodule_iff {α : ℝ} {n : ℕ} {f : PluriharmonicFock α n} :
    f ∈ holoSubmodule α n ↔ ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      Differentiable ℂ g ∧ f.toLp =ᵐ[gaussianMeasure α 2 n] g := Iff.rfl
theorem mem_holoSubmodule_iff_differentiable {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {f : PluriharmonicFock α n} :
    f ∈ holoSubmodule α n ↔ Differentiable ℂ (f : EuclideanSpace ℂ (Fin n) → ℂ) :=
  ⟨fun ⟨g, hg, hae⟩ ↦ by rwa [f.eq_of_ae_eq (isPluriharmonic_of_differentiable hg) hae],
    fun hf ↦ ⟨f, hf, f.coeFn_ae_eq⟩⟩
theorem isClosed_holoSubmodule {α : ℝ} [hα : Fact (0 < α)] (n : ℕ) :
    IsClosed (holoSubmodule α n : Set (PluriharmonicFock α n)) :=
  (isClosed_holomorphicFockL2Submodule hα.out n).preimage (PluriharmonicFock.toLpₗᵢ α n).continuous

/-- Anti-holomorphic subspace $N = \{ \overline{h} \mid h \in \mathcal{F}_\alpha^2, h(0) = 0 \}
\subseteq \mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def antiHoloZeroSubmodule (α : ℝ) (n : ℕ) : Submodule ℂ (PluriharmonicFock α n) where
  carrier := {f | ∃ h : EuclideanSpace ℂ (Fin n) → ℂ,
    Differentiable ℂ h ∧ h 0 = 0 ∧ f.toLp =ᵐ[gaussianMeasure α 2 n] fun z ↦ conj (h z)}
  zero_mem' := ⟨0, differentiable_const 0, rfl,
    (Lp.coeFn_zero ℂ 2 _).trans (ae_of_all _ fun _ ↦ by simp)⟩
  add_mem' := fun {u v} ⟨h₁, hh₁, h₁0, hu⟩ ⟨h₂, hh₂, h₂0, hv⟩ ↦
    ⟨h₁ + h₂, hh₁.add hh₂, by simp [h₁0, h₂0], (Lp.coeFn_add u.toLp v.toLp).trans (by
      filter_upwards [hu, hv] with z hz₁ hz₂; simp [hz₁, hz₂, map_add])⟩
  smul_mem' := fun c {u} ⟨h, hh, h0, hu⟩ ↦
    ⟨conj c • h, hh.const_smul (conj c), by simp [h0], (Lp.coeFn_smul c u.toLp).trans (by
      filter_upwards [hu] with z hz; simp [hz, map_mul])⟩

@[simp] theorem mem_antiHoloZeroSubmodule_iff {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {f : PluriharmonicFock α n} :
    f ∈ antiHoloZeroSubmodule α n ↔ ∃ h : EuclideanSpace ℂ (Fin n) → ℂ,
      Differentiable ℂ h ∧ h 0 = 0 ∧ ∀ z, f z = conj (h z) :=
  ⟨fun ⟨h, hh, h0, hae⟩ ↦ ⟨h, hh, h0, congrFun (f.eq_of_ae_eq
      (isPluriharmonic_conj_of_differentiable hh) hae)⟩,
    fun ⟨h, hh, h0, heq⟩ ↦ ⟨h, hh, h0, f.coeFn_ae_eq.trans (Eventually.of_forall heq)⟩⟩

private lemma memLp_conj_iff_memLp {α : ℝ} {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hc : Continuous h) :
    MemLp (fun z ↦ conj (h z)) 2 (gaussianMeasure α 2 n) ↔ MemLp h 2 (gaussianMeasure α 2 n) := by
  have heq : eLpNorm (fun z ↦ conj (h z)) 2 (gaussianMeasure α 2 n) =
      eLpNorm h 2 (gaussianMeasure α 2 n) :=
    eLpNorm_congr_norm_ae (Complex.continuous_conj.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ Complex.norm_conj (h z))
  rw [MemLp, MemLp, heq]

/-- Isometric embedding `HolomorphicFock α n →ₗᵢ[ℂ] PluriharmonicFock α n` onto `holoSubmodule`. -/
@[expose] def holoToPH (α : ℝ) (n : ℕ) :
    HolomorphicFock α n →ₗᵢ[ℂ] PluriharmonicFock α n where
  toFun g := ⟨g.toLp, mem_pluriharmonicL2Submodule_iff.mpr
    ⟨g, isPluriharmonic_of_differentiable g.differentiable, g.coeFn_ae_eq⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl
@[simp] theorem holoToPH_apply {α : ℝ} [Fact (0 < α)] {n : ℕ} (g : HolomorphicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) : holoToPH α n g z = g z :=
  congrFun (PluriharmonicFock.eq_of_ae_eq (holoToPH α n g)
    (isPluriharmonic_of_differentiable g.differentiable) g.coeFn_ae_eq) z
theorem mem_holoSubmodule_holoToPH {α : ℝ} {n : ℕ} (g : HolomorphicFock α n) :
    holoToPH α n g ∈ holoSubmodule α n :=
  mem_holoSubmodule_iff.mpr ⟨g, g.differentiable, g.coeFn_ae_eq⟩
theorem range_holoToPH_eq (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    LinearMap.range (holoToPH α n).toLinearMap = holoSubmodule α n := by
  ext f; simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap,
    mem_holoSubmodule_iff_differentiable]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hf ↦ ⟨HolomorphicFock.ofEntire hf f.memLp, by ext z; simp⟩⟩
  subst hg; rw [show (holoToPH α n g : _ → _) = g from funext (holoToPH_apply g)]
  exact g.differentiable

/-- Conjugate-linear isometric embedding `h ↦ conj ∘ h` into `PluriharmonicFock α n`. -/
def antiHoloToPH (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    HolomorphicFock α n →ₛₗᵢ[starRingEnd ℂ] PluriharmonicFock α n where
  toFun h := PluriharmonicFock.ofPluriharmonic
    (isPluriharmonic_conj_of_differentiable h.differentiable)
    ((memLp_conj_iff_memLp h.continuous).mpr h.memLp)
  map_add' h₁ h₂ := by ext z; simp [PluriharmonicFock.ofPluriharmonic_apply]
  map_smul' c h := by ext z; simp [PluriharmonicFock.ofPluriharmonic_apply]
  norm_map' h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PluriharmonicFock.norm_sq_eq_integral, HolomorphicFock.norm_sq_eq_integral]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [PluriharmonicFock.ofPluriharmonic_apply])
@[simp] theorem antiHoloToPH_apply {α : ℝ} [Fact (0 < α)] {n : ℕ} (h : HolomorphicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) : antiHoloToPH α n h z = conj (h z) :=
  PluriharmonicFock.ofPluriharmonic_apply (isPluriharmonic_conj_of_differentiable h.differentiable)
    _ z
theorem inner_antiHoloToPH {α : ℝ} [Fact (0 < α)] {n : ℕ} (h₁ h₂ : HolomorphicFock α n) :
    ⟪antiHoloToPH α n h₁, antiHoloToPH α n h₂⟫_ℂ = ⟪h₂, h₁⟫_ℂ := by
  rw [PluriharmonicFock.inner_eq_integral, HolomorphicFock.inner_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [mul_comm])
theorem mem_antiHoloZeroSubmodule_antiHoloToPH {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {h : HolomorphicFock α n} (hh0 : h 0 = 0) : antiHoloToPH α n h ∈ antiHoloZeroSubmodule α n :=
  mem_antiHoloZeroSubmodule_iff.mpr ⟨h, h.differentiable, hh0, antiHoloToPH_apply h⟩

private lemma poincare_decomp_memLp {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) :
    ∃ g h : HolomorphicFock α n, h 0 = 0 ∧ ∀ z, f z = g z + conj (h z) := by
  obtain ⟨g₀, h₀, hg₀, hh₀, hh₀0, hdec⟩ := exists_entire_decomp_of_isPluriharmonic f.isPluriharmonic
  have hm₂ : MemLp (f : _ → _) (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by simpa using f.memLp
  exact ⟨HolomorphicFock.ofEntire hg₀
      (by simpa using memLp_holo_of_isPluriharmonic hα.out (by norm_num) hg₀ hh₀ hh₀0 hdec hm₂),
    HolomorphicFock.ofEntire hh₀
      (by simpa using memLp_antiHolo_of_isPluriharmonic hα.out (by norm_num) hg₀ hh₀ hh₀0 hdec hm₂),
    by simp [hh₀0], fun z ↦ by simp [hdec z]⟩

/-- $N = M^\perp$ in $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
theorem antiHoloZeroSubmodule_eq_orthogonal (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    antiHoloZeroSubmodule α n = (holoSubmodule α n)ᗮ := by
  have hle : antiHoloZeroSubmodule α n ≤ (holoSubmodule α n)ᗮ := fun f hf ↦ by
    rw [Submodule.mem_orthogonal]; intro g hg
    obtain ⟨h, hh, hh0, hfeq⟩ := mem_antiHoloZeroSubmodule_iff.mp hf
    have hm_h := (memLp_conj_iff_memLp hh.continuous).mp (f.memLp.ae_eq (Eventually.of_forall hfeq))
    have hint0 := integral_entire_gaussianMeasure_eq_zero hα.out two_pos
      ((mem_holoSubmodule_iff_differentiable.mp hg).mul hh)
      (memLp_one_iff_integrable.mp (g.memLp.mul hm_h))
    rw [PluriharmonicFock.inner_eq_integral, show (∫ z, conj (g z) * f z ∂gaussianMeasure α 2 n) =
        conj (∫ z, g z * h z ∂gaussianMeasure α 2 n) by
      rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [hfeq z])]
    simpa [hh0] using congrArg conj hint0
  refine le_antisymm hle fun f hf ↦ ?_
  obtain ⟨g, h, hh0, hdec⟩ := poincare_decomp_memLp f
  have hgm := mem_holoSubmodule_holoToPH g
  have hhn := mem_antiHoloZeroSubmodule_antiHoloToPH hh0
  have hf_split : f = holoToPH α n g + antiHoloToPH α n h := by ext z; simp [hdec z]
  have hgf : ⟪holoToPH α n g, f⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hf _ hgm
  rw [hf_split, inner_add_right, (Submodule.mem_orthogonal _ _).mp (hle hhn) _ hgm,
    add_zero, inner_self_eq_zero] at hgf
  rw [hf_split, hgf, zero_add]; exact hhn

theorem isClosed_antiHoloZeroSubmodule (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    IsClosed (antiHoloZeroSubmodule α n : Set (PluriharmonicFock α n)) := by
  rw [antiHoloZeroSubmodule_eq_orthogonal]; exact Submodule.isClosed_orthogonal _
theorem holoSubmodule_orthogonal_antiHoloZeroSubmodule (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    holoSubmodule α n ⟂ antiHoloZeroSubmodule α n := by
  rw [antiHoloZeroSubmodule_eq_orthogonal]; exact Submodule.isOrtho_orthogonal_right _
instance instHasOrthogonalProjectionHoloSubmodule (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (holoSubmodule α n).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ (holoSubmodule α n)
    (isClosed_holoSubmodule (α := α) n).completeSpace_coe
instance instHasOrthogonalProjectionAntiHoloZeroSubmodule (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (antiHoloZeroSubmodule α n).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ (antiHoloZeroSubmodule α n)
    (isClosed_antiHoloZeroSubmodule α n).completeSpace_coe
theorem holoSubmodule_sup_antiHoloZeroSubmodule_eq_top (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    holoSubmodule α n ⊔ antiHoloZeroSubmodule α n = ⊤ := by
  rw [antiHoloZeroSubmodule_eq_orthogonal]; exact (holoSubmodule α n).isCompl_orthogonal.sup_eq_top

/-- Orthogonal projection $P_M$ onto $M$ in $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def holoProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (holoSubmodule α n).starProjection
/-- Orthogonal projection $P_N$ onto $N$ in $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def antiHoloProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (antiHoloZeroSubmodule α n).starProjection
/-- Holomorphic Poincaré component `g : HolomorphicFock α n` of `f : PluriharmonicFock α n`. -/
def holoPart {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) : HolomorphicFock α n :=
  (poincare_decomp_memLp f).choose
/-- Anti-holomorphic Poincaré component `h : HolomorphicFock α n` (`h 0 = 0`) of `f`. -/
def antiHoloPart {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    HolomorphicFock α n := (poincare_decomp_memLp f).choose_spec.choose

@[simp] theorem antiHoloPart_zero_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) : antiHoloPart f 0 = 0 :=
  (poincare_decomp_memLp f).choose_spec.choose_spec.1
theorem eq_holoPart_add_conj_antiHoloPart {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    f z = holoPart f z + conj (antiHoloPart f z) :=
  (poincare_decomp_memLp f).choose_spec.choose_spec.2 z
theorem eq_holoToPH_add_antiHoloToPH {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    f = holoToPH α n (holoPart f) + antiHoloToPH α n (antiHoloPart f) := by
  ext z; simp [eq_holoPart_add_conj_antiHoloPart f z]

theorem holoPart_eq_of_decomp {α : ℝ} [Fact (0 < α)] {n : ℕ} {f : PluriharmonicFock α n}
    {g h : HolomorphicFock α n} (hh0 : h 0 = 0) (hdec : ∀ z, f z = g z + conj (h z)) :
    holoPart f = g ∧ antiHoloPart f = h := by
  obtain ⟨hg, hh⟩ := entire_add_conj_unique (holoPart f).differentiable
    (antiHoloPart f).differentiable g.differentiable h.differentiable (antiHoloPart_zero_apply f)
    hh0 (fun z ↦ (eq_holoPart_add_conj_antiHoloPart f z).symm.trans (hdec z))
  exact ⟨HolomorphicFock.ext (congrFun hg), HolomorphicFock.ext (congrFun hh)⟩

theorem holoProj_apply_eq {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    holoProj α n f = holoToPH α n (holoPart f) :=
  Submodule.eq_starProjection_of_mem_orthogonal' (mem_holoSubmodule_holoToPH _)
    (by rw [← antiHoloZeroSubmodule_eq_orthogonal]
        exact mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply f))
    (eq_holoToPH_add_antiHoloToPH f)

theorem antiHoloProj_apply_eq {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    antiHoloProj α n f = antiHoloToPH α n (antiHoloPart f) :=
  Submodule.eq_starProjection_of_mem_orthogonal'
    (mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply f))
    ((Submodule.mem_orthogonal _ _).mpr fun _ hv ↦
      (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).symm.inner_eq hv
        (mem_holoSubmodule_holoToPH _))
    ((eq_holoToPH_add_antiHoloToPH f).trans (add_comm _ _))

theorem norm_sq_eq_holoPart_add_antiHoloPart {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) : ‖f‖ ^ 2 = ‖holoPart f‖ ^ 2 + ‖antiHoloPart f‖ ^ 2 := by
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).inner_eq
      (mem_holoSubmodule_holoToPH (holoPart f))
      (mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply f)))
  rw [← eq_holoToPH_add_antiHoloToPH f, (holoToPH α n).norm_map, (antiHoloToPH α n).norm_map]
    at hpyth
  simpa only [sq] using hpyth

theorem norm_holoPart_le {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    ‖holoPart f‖ ≤ ‖f‖ := le_of_sq_le_sq
  (by linarith [norm_sq_eq_holoPart_add_antiHoloPart f, sq_nonneg ‖antiHoloPart f‖]) (norm_nonneg _)
theorem norm_antiHoloPart_le {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    ‖antiHoloPart f‖ ≤ ‖f‖ := le_of_sq_le_sq
  (by linarith [norm_sq_eq_holoPart_add_antiHoloPart f, sq_nonneg ‖holoPart f‖]) (norm_nonneg _)

instance PluriharmonicFock.instSeparableSpace (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    SeparableSpace (PluriharmonicFock α n) :=
  let Φ : HolomorphicFock α n × HolomorphicFock α n → PluriharmonicFock α n :=
    fun p ↦ holoToPH α n p.1 + antiHoloToPH α n p.2
  (Function.Surjective.denseRange (f := Φ) fun f ↦
    ⟨(holoPart f, antiHoloPart f), (eq_holoToPH_add_antiHoloToPH f).symm⟩).separableSpace
    (((holoToPH α n).continuous.comp continuous_fst).add
      ((antiHoloToPH α n).continuous.comp continuous_snd))

end OrthogonalSplitting

/-! ### 4. Pluriharmonic Reproducing Kernel $K_{ph,\alpha}$ and $k_{ph,\alpha}$ -/

section ReproducingKernel

/-- Pluriharmonic reproducing kernel `K_{ph,α}(·, z) ∈ PluriharmonicFock α n`. -/
def pluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    PluriharmonicFock α n :=
  holoToPH α n (fockKernel α n z) + antiHoloToPH α n (fockKernel α n z - fockKernel α n 0)

@[simp] theorem pluriharmonicKernel_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) : pluriharmonicKernel α n z w =
      Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) + Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) - 1 := by
  simp only [pluriharmonicKernel, PluriharmonicFock.add_apply, holoToPH_apply, map_sub,
    PluriharmonicFock.sub_apply, antiHoloToPH_apply, fockKernel_apply, inner_zero_left, zero_div,
    Complex.exp_zero, map_one, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, inner_conj_symm]
  ring

@[simp] theorem inner_pluriharmonicKernel_left {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (f : PluriharmonicFock α n) :
    ⟪pluriharmonicKernel α n z, f⟫_ℂ = f z := by
  have hperp := holoSubmodule_orthogonal_antiHoloZeroSubmodule α n
  have h1 := hperp.inner_eq (mem_holoSubmodule_holoToPH (fockKernel α n z))
    (mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply f))
  have h2 := hperp.symm.inner_eq (mem_antiHoloZeroSubmodule_antiHoloToPH (by simp :
    (fockKernel α n z - fockKernel α n 0) 0 = 0)) (mem_holoSubmodule_holoToPH (holoPart f))
  conv_lhs => rw [pluriharmonicKernel, eq_holoToPH_add_antiHoloToPH f]
  rw [inner_add_left, inner_add_right, inner_add_right, h1, h2, add_zero, zero_add,
    (holoToPH α n).inner_map_map, inner_fockKernel_left, inner_antiHoloToPH,
    ← inner_conj_symm (antiHoloPart f), inner_sub_left, inner_fockKernel_left,
    inner_fockKernel_left, antiHoloPart_zero_apply, sub_zero,
    ← eq_holoPart_add_conj_antiHoloPart f z]

theorem inner_pluriharmonicKernel {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) :
    ⟪pluriharmonicKernel α n z, pluriharmonicKernel α n w⟫_ℂ = pluriharmonicKernel α n w z := by
  rw [inner_pluriharmonicKernel_left]

theorem norm_pluriharmonicKernel_sq {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖pluriharmonicKernel α n z‖ ^ 2 = 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
  have h1 : pluriharmonicKernel α n z z = ((2 * Real.exp (‖z‖ ^ 2 / α) - 1 : ℝ) : ℂ) := by
    rw [pluriharmonicKernel_apply, show ⟪z, z⟫_ℂ / (α : ℂ) = ((‖z‖ ^ 2 / α : ℝ) : ℂ) by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, ← Complex.ofReal_exp]; push_cast; ring
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_pluriharmonicKernel, h1]; exact Complex.ofReal_re _

theorem pluriharmonicKernel_ne_zero (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : pluriharmonicKernel α n z ≠ 0 := by
  intro h0; have hsq := norm_pluriharmonicKernel_sq (α := α) z
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) (Fact.out : 0 < α).le)]

/-- Normalized pluriharmonic reproducing kernel `k_{ph,α}(·, z)`. -/
@[expose] def normPluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : PluriharmonicFock α n :=
  ‖pluriharmonicKernel α n z‖⁻¹ • pluriharmonicKernel α n z
theorem normPluriharmonicKernel_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    normPluriharmonicKernel α n z = ‖pluriharmonicKernel α n z‖⁻¹ • pluriharmonicKernel α n z := rfl

theorem normPluriharmonicKernel_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) : normPluriharmonicKernel α n z w =
      pluriharmonicKernel α n z w / ((Real.sqrt (2 * Real.exp (‖z‖ ^ 2 / α) - 1) : ℝ) : ℂ) := by
  have hnorm : ‖pluriharmonicKernel α n z‖ = Real.sqrt (2 * Real.exp (‖z‖ ^ 2 / α) - 1) := by
    rw [← norm_pluriharmonicKernel_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [normPluriharmonicKernel_def, ← Complex.coe_smul, PluriharmonicFock.smul_apply, hnorm,
    Complex.ofReal_inv, inv_mul_eq_div]

@[simp] theorem norm_normPluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ‖normPluriharmonicKernel α n z‖ = 1 := by
  rw [normPluriharmonicKernel_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pluriharmonicKernel_ne_zero α n z))]

/-- Orthonormal-basis series representation of $K_{ph,\alpha}$ (Subsection 2.1, L124). -/
theorem hasSum_onb_pluriharmonicKernel {α : ℝ} [Fact (0 < α)] {n : ℕ} {ι : Type*}
    (e : HilbertBasis ι ℂ (PluriharmonicFock α n)) (z w : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun i ↦ e i z * conj (e i w)) (pluriharmonicKernel α n w z) := by
  have h := e.hasSum_inner_mul_inner (pluriharmonicKernel α n z) (pluriharmonicKernel α n w)
  rw [inner_pluriharmonicKernel] at h
  exact h.congr_fun fun i ↦ by
    rw [inner_pluriharmonicKernel_left, ← inner_conj_symm (e i), inner_pluriharmonicKernel_left]

/-- Linear span of `{K_{ph,α}(·, w) | w ∈ ℂⁿ}` is dense in `PluriharmonicFock α n`. -/
theorem topologicalClosure_span_pluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (Submodule.span ℂ (Set.range (pluriharmonicKernel α n))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf; ext z
  rw [PluriharmonicFock.zero_apply, ← inner_pluriharmonicKernel_left z f]
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨z, rfl⟩)

/-- Linear span of `{k_{ph,α}(·, w) | w ∈ ℂⁿ}` is dense in `PluriharmonicFock α n`. -/
theorem topologicalClosure_span_normPluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (Submodule.span ℂ (Set.range (normPluriharmonicKernel α n))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf; ext z
  have horth : ⟪normPluriharmonicKernel α n z, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨z, rfl⟩)
  rw [normPluriharmonicKernel_def, ← Complex.coe_smul, inner_smul_left,
    inner_pluriharmonicKernel_left, Complex.conj_ofReal] at horth
  rw [PluriharmonicFock.zero_apply]
  exact (mul_eq_zero.mp horth).resolve_left (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (pluriharmonicKernel_ne_zero α n z))))

end ReproducingKernel

/-! ### 5. Weak Convergence and Uniform Convergence on Compacts -/

section WeakAndCompactConvergence

/-- Weak convergence to `0` in `PluriharmonicFock α n` is equivalent to norm boundedness plus
pointwise convergence to `0`. -/
theorem tendsto_weak_zero_iff_bounded_and_pointwise {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {f : ℕ → PluriharmonicFock α n} :
    (∀ g : PluriharmonicFock α n, Tendsto (fun m ↦ ⟪g, f m⟫_ℂ) atTop (𝓝 0)) ↔
      (∃ C : ℝ, ∀ m, ‖f m‖ ≤ C) ∧ (∀ w, Tendsto (fun m ↦ f m w) atTop (𝓝 0)) := by
  let T : ℕ → PluriharmonicFock α n →L[ℂ] ℂ := fun m ↦ innerSL ℂ (f m)
  constructor
  · intro hw; refine ⟨?_, fun w ↦ ?_⟩
    · obtain ⟨C, hC⟩ := banach_steinhaus (g := T) fun g ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
          simpa [T, innerSL_apply_apply, norm_inner_symm] using (hw g).norm) 1 one_pos
        refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun m ↦ ‖T m g‖), fun m ↦ ?_⟩
        by_cases hm : m < N + 1
        · exact (Finset.le_sup' (fun k ↦ ‖T k g‖) (Finset.mem_range.mpr hm)).trans
            (le_max_right _ _)
        · have hm1 : ‖T m g‖ < 1 := by
            simpa [T, innerSL_apply_apply, norm_inner_symm, Real.dist_eq,
              abs_of_nonneg (norm_nonneg _)] using hN m (by omega)
          exact hm1.le.trans (le_max_left _ _)
      exact ⟨C, fun m ↦ by simpa [T, innerSL_apply_norm] using hC m⟩
    · simpa only [inner_pluriharmonicKernel_left] using hw (pluriharmonicKernel α n w)
  · rintro ⟨⟨C, hC⟩, hpt⟩ g
    have hD : Dense (Submodule.span ℂ (Set.range (pluriharmonicKernel α n)) :
        Set (PluriharmonicFock α n)) := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_pluriharmonicKernel α n)
    have hlim : Tendsto (fun m ↦ T m g) atTop (𝓝 0) := by
      simpa only [zero_apply] using
        ContinuousLinearMap.tendsto_apply_of_dense (l := atTop) (f := T) (g := 0) hD
          (Eventually.of_forall fun m ↦ by simpa [T, innerSL_apply_norm] using hC m)
          (fun x hx ↦ by
            refine Submodule.span_induction ?_ (by simp)
              (fun _ _ _ _ hu hv ↦ by simpa [map_add] using hu.add hv)
              (fun c _ _ hu ↦ by simpa [map_smul] using hu.const_smul c) hx
            rintro _ ⟨w, rfl⟩
            have hconj : Tendsto (fun m ↦ conj (f m w)) atTop (𝓝 0) := by
              simpa only [Function.comp_def, map_zero] using
                (Complex.continuous_conj.tendsto 0).comp (hpt w)
            simpa only [zero_apply] using hconj.congr fun m ↦ by
              simp [T, innerSL_apply_apply, ← inner_conj_symm (f m)]) g
    have hconj : Tendsto (fun m ↦ conj (T m g)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (Complex.continuous_conj.tendsto 0).comp hlim
    exact hconj.congr fun m ↦ by simp [T, innerSL_apply_apply, inner_conj_symm]

/-- Weak convergence to `0` in `PluriharmonicFock α n` in terms of normalized reproducing kernels
`normPluriharmonicKernel` (Subsection 2.1, L130). -/
theorem tendsto_weak_zero_iff_bounded_and_tendsto_normPluriharmonicKernel {α : ℝ} [Fact (0 < α)]
    {n : ℕ} {f : ℕ → PluriharmonicFock α n} :
    (∀ g : PluriharmonicFock α n, Tendsto (fun m ↦ ⟪g, f m⟫_ℂ) atTop (𝓝 0)) ↔
      (∃ C : ℝ, ∀ m, ‖f m‖ ≤ C) ∧
        (∀ w, Tendsto (fun m ↦ ⟪normPluriharmonicKernel α n w, f m⟫_ℂ) atTop (𝓝 0)) := by
  rw [tendsto_weak_zero_iff_bounded_and_pointwise]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  rw [show (fun m ↦ ⟪normPluriharmonicKernel α n w, f m⟫_ℂ) =
      fun m ↦ (‖pluriharmonicKernel α n w‖ : ℂ)⁻¹ * f m w from
    funext fun m ↦ by simp [normPluriharmonicKernel_def, ← Complex.coe_smul, inner_smul_left]]
  refine ⟨fun h ↦ by simpa using h.const_mul (‖pluriharmonicKernel α n w‖ : ℂ)⁻¹, fun h ↦ ?_⟩
  have hne : (‖pluriharmonicKernel α n w‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pluriharmonicKernel_ne_zero α n w))
  simpa [← mul_assoc, mul_inv_cancel₀ hne] using h.const_mul (‖pluriharmonicKernel α n w‖ : ℂ)

private lemma dist_fin_chain_le {α : Type*} [PseudoMetricSpace α] :
    ∀ {n : ℕ} (q : Fin (n + 1) → α),
      dist (q 0) (q (Fin.last n)) ≤ ∑ k : Fin n, dist (q k.castSucc) (q k.succ)
  | 0, _ => by simp
  | n + 1, q => (dist_triangle _ (q (Fin.last n).castSucc) _).trans <| by
      have hrec := dist_fin_chain_le fun j : Fin (n + 1) ↦ q j.castSucc
      rw [Fin.sum_univ_castSucc, Fin.succ_last]
      have hterm : (∑ i : Fin n, dist (q i.castSucc.castSucc) (q i.succ.castSucc)) =
          ∑ i : Fin n, dist (q i.castSucc.castSucc) (q i.castSucc.succ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
      rw [Fin.castSucc_zero] at hrec
      rw [← hterm]
      exact add_le_add hrec le_rfl

private lemma entire_dist_le_of_mem_closedBall {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {R C : ℝ} (hR : 0 ≤ R) (g : HolomorphicFock α n) (hg : ‖g‖ ≤ C)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ closedBall 0 R) (hw : w ∈ closedBall 0 R)
    (hzw : dist z w < 1) :
    dist (g z) (g w) ≤ (n : ℝ) * (pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) *
      Real.exp ((2 * R + 2) ^ 2 / (2 * α)) * C) * dist z w := by
  have hαpos : 0 < α := hα.out
  have hG_pos : 0 < pointEvalEntireGlobalConst n 2 α :=
    pointEvalEntireGlobalConst_pos n two_pos hαpos
  set M : ℝ := pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) *
    Real.exp ((2 * R + 2) ^ 2 / (2 * α)) * C
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (Real.rpow_nonneg hG_pos.le _) (Real.exp_pos _).le)
    ((norm_nonneg g).trans hg)
  let p : Fin (n + 1) → EuclideanSpace ℂ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k.1 then w i else z i)
  have hp_norm : ∀ k : Fin (n + 1), ‖p k‖ ≤ 2 * R := fun k ↦ by
    have hsq : ‖p k‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖p k i‖ ^ 2 ≤ ∑ i : Fin n, (‖z i‖ ^ 2 + ‖w i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              dsimp [p]; split_ifs <;> linarith [sq_nonneg ‖z i‖, sq_nonneg ‖w i‖]
        _ = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
        _ ≤ (‖z‖ + ‖w‖) ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
    exact (le_of_sq_le_sq hsq (by positivity)).trans
      (by linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp hw])
  have hstep : ∀ k : Fin n, dist (g (p k.castSucc)) (g (p k.succ)) ≤ M * dist z w := fun k ↦ by
    let v : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
    let slice : ℂ → EuclideanSpace ℂ (Fin n) := fun u ↦ p k.castSucc + (u - z k) • v
    have hslice_w : slice (w k) = p k.succ := by
      ext i; by_cases hik : i = k
      · subst hik; have h1 : v i = 1 := Pi.single_eq_same (M := fun _ ↦ ℂ) i (1 : ℂ)
        simp [slice, p, h1]
      · have h0 : v i = 0 := Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hik (1 : ℂ)
        have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by have := Fin.val_ne_of_ne hik; omega
        simp [slice, p, h0, hiff]
    have hbound : ∀ u ∈ closedBall (z k) (2 * 1), ‖g (slice u)‖ ≤ M := fun u hu ↦ by
      have hu2 : ‖u - z k‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hu
      have hv1 : ‖v‖ ≤ 1 := by simp [v]
      have hsu : ‖slice u‖ ≤ 2 * R + 2 := (norm_add_le _ _).trans (by
        rw [norm_smul]; nlinarith [hp_norm k.castSucc, hu2, hv1, norm_nonneg (u - z k)])
      have hpe := pointEval_entire_global_le (n := n) (p := 2) (α := α) two_pos hαpos (slice u)
        g.differentiable (by simpa using g.memLp)
      have heLp : (eLpNorm (g : _ → _) (ENNReal.ofReal 2) (gaussianMeasure α 2 n)).toReal =
          ‖g‖ := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
          eLpNorm_congr_ae g.coeFn_ae_eq.symm, ← Lp.norm_def, g.norm_toLp]
      rw [heLp, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hpe
      have hexp_le : Real.exp (‖slice u‖ ^ 2 / (2 * α)) ≤ Real.exp ((2 * R + 2) ^ 2 / (2 * α)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hsu))
          (by positivity))
      have hrpow_nn : 0 ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg hG_pos.le _
      calc ‖g (slice u)‖ ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) *
            Real.exp (‖slice u‖ ^ 2 / (2 * α)) * ‖g‖ := hpe.trans_eq (by ring)
        _ ≤ M := by dsimp [M]; gcongr
    have hwk : w k ∈ ball (z k) 1 := by
      rw [mem_ball, dist_eq_norm]
      exact (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - z) k :
        ‖w k - z k‖ ≤ ‖w - z‖).trans_lt (by rwa [dist_comm, dist_eq_norm] at hzw)
    have hcauchy := TauCeti.dist_le_of_forall_mem_closedBall_two_mul_norm_le isOpen_univ
      (g.differentiable.comp ((differentiable_const _).add
        ((differentiable_id.sub (differentiable_const _)).smul_const v))).differentiableOn
      zero_lt_one (subset_univ _) hbound (mem_ball_self zero_lt_one) hwk
    change dist (g (slice (z k))) (g (slice (w k))) ≤ M / 1 * dist (z k) (w k) at hcauchy
    rw [show slice (z k) = p k.castSucc by simp [slice], hslice_w, div_one] at hcauchy
    exact hcauchy.trans (mul_le_mul_of_nonneg_left (by
      rw [dist_eq_norm, dist_eq_norm]; simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - w) k)
      hM_nn)
  calc dist (g z) (g w) = dist (g (p 0)) (g (p (Fin.last n))) := by
        rw [show p 0 = z by ext i; simp [p], show p (Fin.last n) = w by ext i; simp [p, i.isLt]]
    _ ≤ ∑ k : Fin n, dist (g (p k.castSucc)) (g (p k.succ)) := dist_fin_chain_le (g ∘ p)
    _ ≤ ∑ _ : Fin n, M * dist z w := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (n : ℝ) * M * dist z w := by simp [mul_assoc]

/-- Boundedness in `PluriharmonicFock α n` plus pointwise convergence to `0` implies uniform
convergence to `0` on every compact subset of `ℂⁿ` (Section 2.4, L465–471). -/
theorem tendstoUniformlyOn_compact_of_bounded_and_pointwise {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {f : ℕ → PluriharmonicFock α n} {C : ℝ} (hC : ∀ m, ‖f m‖ ≤ C)
    (hpt : ∀ w, Tendsto (fun m ↦ f m w) atTop (𝓝 0))
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m z ↦ f m z) (fun _ ↦ 0) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  set R : ℝ := max R₀ 0
  have hKR : K ⊆ closedBall (0 : EuclideanSpace ℂ (Fin n)) R :=
    hKR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  set M : ℝ := pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) *
    Real.exp ((2 * R + 2) ^ 2 / (2 * α)) * C
  set L : ℝ := 2 * (n : ℝ) * M + 1
  have hL : 0 < L := by
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (pointEvalEntireGlobalConst_pos n two_pos Fact.out).le _) (Real.exp_pos _).le)
      ((norm_nonneg (f 0)).trans (hC 0))
    dsimp [L]; positivity
  set δ : ℝ := min (1 / 2) (ε / (2 * L))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨t, htK, ht_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun w _ ↦ isOpen_ball (x := w) (ε := δ))
    (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hδ⟩)
  refine (ht_fin.eventually_all.mpr fun w _ ↦
    ((Metric.tendsto_nhds.mp (hpt w) (ε / 2) (half_pos hε)).mono fun m hm ↦
      show dist 0 (f m w) < ε / 2 by rwa [dist_comm])).mono fun m hm z hz ↦ ?_
  obtain ⟨w, hwt, hzw_ball⟩ := mem_iUnion₂.mp (hcov hz)
  have hzw : dist z w < δ := mem_ball.mp hzw_ball
  have hzw1 : dist z w < 1 := lt_trans (hzw.trans_le (min_le_left _ _)) (by norm_num)
  have hdz := entire_dist_le_of_mem_closedBall (le_max_right R₀ 0) (holoPart (f m))
    ((norm_holoPart_le (f m)).trans (hC m)) (hKR hz) (hKR (htK hwt)) hzw1
  have hda := entire_dist_le_of_mem_closedBall (le_max_right R₀ 0) (antiHoloPart (f m))
    ((norm_antiHoloPart_le (f m)).trans (hC m)) (hKR hz) (hKR (htK hwt)) hzw1
  have hconj : dist (conj (antiHoloPart (f m) z)) (conj (antiHoloPart (f m) w)) =
      dist (antiHoloPart (f m) z) (antiHoloPart (f m) w) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
  have htri : dist (f m z) (f m w) ≤ dist (holoPart (f m) z) (holoPart (f m) w) +
      dist (conj (antiHoloPart (f m) z)) (conj (antiHoloPart (f m) w)) := by
    rw [eq_holoPart_add_conj_antiHoloPart (f m) z, eq_holoPart_add_conj_antiHoloPart (f m) w,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]; exact norm_add_le _ _
  have hclose : dist (f m z) (f m w) < ε / 2 :=
    ((by linarith [htri, hdz, hda, hconj] : dist (f m z) (f m w) ≤ 2 * (n : ℝ) * M * dist z w).trans
      (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 by norm_num])
        dist_nonneg)).trans_lt
      ((mul_lt_mul_of_pos_left hzw hL).trans_le
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le).trans_eq (by field_simp [hL.ne'])))
  exact (dist_comm (0 : ℂ) (f m z)).trans_lt
    ((dist_triangle (f m z) (f m w) 0).trans_lt (by rw [dist_comm (f m w) 0]; linarith [hm w hwt]))

/-- Weak convergence to `0` in `PluriharmonicFock α n` is equivalent to norm boundedness plus
uniform convergence to `0` on compact subsets of `ℂⁿ`. -/
theorem tendsto_weak_zero_iff_bounded_and_tendstoUniformlyOn_compact {α : ℝ} [Fact (0 < α)]
    {n : ℕ} {f : ℕ → PluriharmonicFock α n} :
    (∀ g : PluriharmonicFock α n, Tendsto (fun m ↦ ⟪g, f m⟫_ℂ) atTop (𝓝 0)) ↔
      (∃ C : ℝ, ∀ m, ‖f m‖ ≤ C) ∧
        (∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
          TendstoUniformlyOn (fun m z ↦ f m z) (fun _ ↦ 0) atTop K) := by
  rw [tendsto_weak_zero_iff_bounded_and_pointwise]
  refine and_congr_right fun ⟨C, hC⟩ ↦ ⟨fun hpt K hK ↦
    tendstoUniformlyOn_compact_of_bounded_and_pointwise hC hpt hK, fun hunif w ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.mp (hunif {w} isCompact_singleton)) ε hε).mono fun m hm ↦ by
        rw [dist_comm]; exact hm w (mem_singleton w)⟩

end WeakAndCompactConvergence

end Papers.arxiv_2605_23256
