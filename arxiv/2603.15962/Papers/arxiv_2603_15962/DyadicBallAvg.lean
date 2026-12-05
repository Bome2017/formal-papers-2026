module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Dyadic Ball-Average Operators, Sub-`L^1` Cube-Grid Estimates, and Shell Decomposition

Ball-integrated bilinear operators `bilinearBallAvg` and `eBilinearBallAvg` (`B_R(f, g)(x) =
∫_{‖y‖ < R} f(x - y) g(x + y) dy`, specializing at `R = 2^{-k}` to `B_k(f, g)` in Section 4.2 of
Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials*, `arXiv:2603.15962v1`), their
global `L^1` shear bound, the cube-grid `L^p × L^q → L^r` estimate (`r ≤ 1`), and dyadic shell
weights for the Bessel kernel:

1. **Ball-average operators**: `bilinearBallAvg`, `eBilinearBallAvg`, `congr_ae` invariance,
   `AEStronglyMeasurable` / `AEMeasurable` preservation, and `lintegral_eBilinearBallAvg_le`.
2. **Sub-`L^1` localized `L^r` bound** (Section 4.2): `exists_eLpNorm_eBilinearBallAvg_le` and
   `exists_eLpNorm_bilinearBallAvg_le` for `1 ≤ p, q < ∞`, `1 / p + 1 / q = 1 / r`, `r ≤ 1`.
3. **Dyadic shell weights and summability** (Section 4.2): `dyadicBesselWeight`,
   `dyadicBesselWeight_of_nonneg`, `dyadicBesselWeight_of_neg`, and
   `summable_dyadicBesselWeight_mul_rpow`.

## Main declarations

* `Papers.arxiv_2603_15962.bilinearBallAvg`, `Papers.arxiv_2603_15962.eBilinearBallAvg`,
  `Papers.arxiv_2603_15962.lintegral_eBilinearBallAvg_le`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_eBilinearBallAvg_le`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBallAvg_le`.
* `Papers.arxiv_2603_15962.dyadicBesselWeight`,
  `Papers.arxiv_2603_15962.summable_dyadicBesselWeight_mul_rpow`.

## Source correspondence

* `arXiv:2603.15962v1`: Section 4.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

section BallAvgOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **ball-integrated bilinear operator**
`B_R(f, g)(x) = ∫_{y ∈ ball 0 R} f(x - y) g(x + y) dy` on a real inner product space `E`,
specializing at dyadic radius `R = 2^{-k}` to the scale-`k` ball average `B_k(f, g)`. -/
def bilinearBallAvg (R : ℝ) (f g : E → ℝ) (x : E) : ℝ :=
  ∫ y in ball (0 : E) R, f (x - y) * g (x + y)

/-- Definitional formula for `bilinearBallAvg`. -/
theorem bilinearBallAvg_def (R : ℝ) (f g : E → ℝ) (x : E) :
    bilinearBallAvg R f g x = ∫ y in ball (0 : E) R, f (x - y) * g (x + y) := by rfl

/-- The extended `ℝ≥0∞`-valued **ball-integrated bilinear operator**
`B_R^+(f, g)(x) = ∫⁻_{y ∈ ball 0 R} f(x - y) g(x + y) dy` on a real inner product space `E`. -/
def eBilinearBallAvg (R : ℝ) (f g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in ball (0 : E) R, f (x - y) * g (x + y)

/-- Definitional formula for `eBilinearBallAvg`. -/
theorem eBilinearBallAvg_def (R : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBallAvg R f g x = ∫⁻ y in ball (0 : E) R, f (x - y) * g (x + y) := by rfl

/-- Pointwise nonnegativity of `bilinearBallAvg` for nonnegative inputs. -/
theorem bilinearBallAvg_nonneg (R : ℝ) {f g : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : E) : 0 ≤ bilinearBallAvg R f g x := by
  rw [bilinearBallAvg_def]
  exact integral_nonneg fun y ↦ mul_nonneg (hf (x - y)) (hg (x + y))

/-- Extended norm domination `‖B_R(f, g)(x)‖ₑ ≤ B_R^+(‖f ·‖ₑ, ‖g ·‖ₑ)(x)`. -/
theorem enorm_bilinearBallAvg_le_eBilinearBallAvg (R : ℝ) (f g : E → ℝ) (x : E) :
    ‖bilinearBallAvg R f g x‖ₑ ≤
      eBilinearBallAvg R (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) x := by
  rw [bilinearBallAvg_def, eBilinearBallAvg_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ ↦ by rw [eNorm_mul])

private lemma ae_ae_sub_add_ball {α : Type*} (R : ℝ) {f₁ f₂ g₁ g₂ : E → α}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ x : E ∂volume, ∀ᵐ y : E ∂(volume.restrict (ball (0 : E) R)),
      f₁ (x - y) = f₂ (x - y) ∧ g₁ (x + y) = g₂ (x + y) := by
  obtain ⟨Bf, hBf_sub, hBf_meas, hBf0⟩ := exists_measurable_superset_of_null hf
  obtain ⟨Bg, hBg_sub, hBg_meas, hBg0⟩ := exists_measurable_superset_of_null hg
  set S : Set (E × E) := {p | p.1 - p.2 ∈ Bf ∨ p.1 + p.2 ∈ Bg}
  have hS_meas : MeasurableSet S :=
    (hBf_meas.preimage (measurable_fst.sub measurable_snd)).union
      (hBg_meas.preimage (measurable_fst.add measurable_snd))
  have hS0 : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine le_antisymm ((lintegral_mono fun y ↦ ?_).trans_eq lintegral_zero) bot_le
    have hsub : ((fun x : E ↦ (x, y)) ⁻¹' S) ⊆ ((· + (-y)) ⁻¹' Bf) ∪ ((· + y) ⁻¹' Bg) := by
      rintro x (h1 | h2)
      · exact Or.inl (by simpa [sub_eq_add_neg] using h1)
      · exact Or.inr h2
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_preimage_add_right, measure_preimage_add_right, hBf0, hBg0, add_zero]
  filter_upwards [(Measure.ae_prod_iff_ae_ae hS_meas.compl).mp (compl_mem_ae_iff.mpr hS0)]
    with x hx
  exact ae_restrict_of_ae (hx.mono fun y hy ↦
    ⟨not_not.mp fun h1 ↦ hy (Or.inl (hBf_sub h1)), not_not.mp fun h2 ↦ hy (Or.inr (hBg_sub h2))⟩)

/-- Almost-everywhere congruence of `bilinearBallAvg`. -/
theorem bilinearBallAvg_congr_ae (R : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    bilinearBallAvg R f₁ g₁ =ᵐ[volume] bilinearBallAvg R f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_ball R hf hg] with x hx
  rw [bilinearBallAvg_def, bilinearBallAvg_def]
  exact integral_congr_ae (hx.mono fun _ hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Almost-everywhere congruence of `eBilinearBallAvg`. -/
theorem eBilinearBallAvg_congr_ae (R : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ≥0∞}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    eBilinearBallAvg R f₁ g₁ =ᵐ[volume] eBilinearBallAvg R f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_ball R hf hg] with x hx
  rw [eBilinearBallAvg_def, eBilinearBallAvg_def]
  exact lintegral_congr_ae (hx.mono fun _ hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Strong a.e.-measurability of `bilinearBallAvg`. -/
theorem aestronglyMeasurable_bilinearBallAvg (R : ℝ) {f g : E → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (bilinearBallAvg R f g) volume := by
  set f₀ := hf.mk f; set g₀ := hg.mk g
  have hmeas : StronglyMeasurable (bilinearBallAvg R f₀ g₀) := by
    rw [funext (bilinearBallAvg_def R f₀ g₀)]
    exact ((hf.stronglyMeasurable_mk.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hg.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.add measurable_snd))).integral_prod_right'
  exact hmeas.aestronglyMeasurable.congr
    (bilinearBallAvg_congr_ae R hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- Almost-everywhere measurability of `eBilinearBallAvg`. -/
theorem aemeasurable_eBilinearBallAvg (R : ℝ) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    AEMeasurable (eBilinearBallAvg R f g) volume := by
  set f₀ := hf.mk f; set g₀ := hg.mk g
  have hmeas : Measurable (eBilinearBallAvg R f₀ g₀) := by
    rw [funext (eBilinearBallAvg_def R f₀ g₀)]
    exact ((hf.measurable_mk.comp (measurable_fst.sub measurable_snd)).mul
      (hg.measurable_mk.comp (measurable_fst.add measurable_snd))).lintegral_prod_right'
  exact hmeas.aemeasurable.congr (eBilinearBallAvg_congr_ae R hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- **Global `L^1` bound for `eBilinearBallAvg`:** for any `R : ℝ` and a.e.-measurable
`f, g : E → ℝ≥0∞`,
`∫⁻ x, eBilinearBallAvg R f g x ≤ 2^{-dim E} * (∫⁻ u, f u) * (∫⁻ v, g v)`. -/
theorem lintegral_eBilinearBallAvg_le (R : ℝ) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    ∫⁻ x : E, eBilinearBallAvg R f g x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) *
        (∫⁻ u : E, f u) * (∫⁻ v : E, g v) := by
  have hH : AEMeasurable (fun p : E × E ↦ f p.1 * g p.2) (volume.prod volume) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ x : E, eBilinearBallAvg R f g x
      ≤ ∫⁻ x : E, ∫⁻ y : E, f (x - y) * g (x + y) :=
        lintegral_mono fun x ↦ by rw [eBilinearBallAvg_def]; exact setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) *
          ∫⁻ u : E, ∫⁻ v : E, f u * g v := lintegral_sub_add_prod hH
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) *
          (∫⁻ u : E, f u) * (∫⁻ v : E, g v) := by rw [lintegral_lintegral_mul hf hg, mul_assoc]

end BallAvgOperators

/-! ### Orthonormal Cube Partition and Localized Sub-`L^1` Estimate -/

section CubePartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def unitCube (m : Fin (Module.finrank ℝ E) → ℤ) : Set E :=
  {x : E | ∀ i, (m i : ℝ) ≤ (stdOrthonormalBasis ℝ E).repr x i ∧
    (stdOrthonormalBasis ℝ E).repr x i < (m i : ℝ) + 1}

private def expandedCube (m : Fin (Module.finrank ℝ E) → ℤ) : Set E :=
  {u : E | ∀ i, (m i : ℝ) - 1 ≤ (stdOrthonormalBasis ℝ E).repr u i ∧
    (stdOrthonormalBasis ℝ E).repr u i < (m i : ℝ) + 2}

private lemma mem_unitCube_iff (m : Fin (Module.finrank ℝ E) → ℤ) (x : E) :
    x ∈ unitCube m ↔ (fun i ↦ ⌊(stdOrthonormalBasis ℝ E).repr x i⌋) = m := by
  simp only [unitCube, Set.mem_ofPred_eq, funext_iff, Int.floor_eq_iff]

private lemma pairwise_disjoint_unitCube :
    Pairwise (Function.onFun Disjoint (unitCube (E := E))) := fun m₁ m₂ hne ↦
  Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    hne (((mem_unitCube_iff m₁ x).mp hx₁).symm.trans ((mem_unitCube_iff m₂ x).mp hx₂))

private lemma iUnion_unitCube :
    (⋃ m : Fin (Module.finrank ℝ E) → ℤ, unitCube (E := E) m) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨_, (mem_unitCube_iff _ x).mpr rfl⟩

private lemma sub_add_mem_expandedCube_of_mem_unitCube
    {m : Fin (Module.finrank ℝ E) → ℤ} {x y : E}
    (hx : x ∈ unitCube m) (hy : y ∈ ball (0 : E) 1) :
    x - y ∈ expandedCube m ∧ x + y ∈ expandedCube m := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E), -1 < b.repr y i ∧ b.repr y i < 1 := fun i ↦ by
    have hle : |b.repr y i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs, b.repr.norm_map] using PiLp.norm_apply_le (b.repr y) i
    exact abs_lt.mp (hle.trans_lt (by simpa using hy))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    { obtain ⟨hx1, hx2⟩ := hx i; obtain ⟨hy1, hy2⟩ := hcoord i
      simp only [map_sub, map_add, PiLp.sub_apply, PiLp.add_apply]
      exact ⟨by linarith, by linarith⟩ }

private lemma expandedCube_eq_iUnion_unitCube (m : Fin (Module.finrank ℝ E) → ℤ) :
    expandedCube (E := E) m =
      ⋃ k : Fin (Module.finrank ℝ E) → Finset.Icc (-1 : ℤ) 1,
        unitCube (E := E) (fun i ↦ m i + (k i : ℤ)) := by
  ext u; simp only [mem_iUnion, mem_unitCube_iff]
  constructor
  · intro hu
    have hk : ∀ i, ⌊(stdOrthonormalBasis ℝ E).repr u i⌋ - m i ∈ Finset.Icc (-1 : ℤ) 1 := fun i ↦ by
      obtain ⟨h1, h2⟩ := hu i
      have hlo : m i - 1 ≤ ⌊(stdOrthonormalBasis ℝ E).repr u i⌋ :=
        Int.le_floor.mpr (by push_cast; linarith)
      have hhi : ⌊(stdOrthonormalBasis ℝ E).repr u i⌋ < m i + 2 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      rw [Finset.mem_Icc]; omega
    exact ⟨fun i ↦ ⟨_, hk i⟩, funext fun i ↦ by dsimp only; omega⟩
  · rintro ⟨k, hk_eq⟩ i
    have hki : ⌊(stdOrthonormalBasis ℝ E).repr u i⌋ = m i + (k i : ℤ) := congr_fun hk_eq i
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp (k i).2
    have hlo := Int.floor_le ((stdOrthonormalBasis ℝ E).repr u i)
    have hhi := Int.lt_floor_add_one ((stdOrthonormalBasis ℝ E).repr u i)
    rw [hki] at hlo hhi; push_cast at hlo hhi
    have hk1' : (-1 : ℝ) ≤ ((k i : ℤ) : ℝ) := by exact_mod_cast hk1
    have hk2' : ((k i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hk2
    exact ⟨by linarith, by linarith⟩

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_coordBox (a b : Fin (Module.finrank ℝ E) → ℝ) :
    MeasurableSet {x : E | ∀ i, a i ≤ (stdOrthonormalBasis ℝ E).repr x i ∧
      (stdOrthonormalBasis ℝ E).repr x i < b i} := by
  have heq : {x : E | ∀ i, a i ≤ (stdOrthonormalBasis ℝ E).repr x i ∧
      (stdOrthonormalBasis ℝ E).repr x i < b i} =
      ⋂ i, (fun x : E ↦ (stdOrthonormalBasis ℝ E).repr x i) ⁻¹' Ico (a i) (b i) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
    (((PiLp.continuous_apply 2 _ i).comp (stdOrthonormalBasis ℝ E).repr.continuous).measurable)

private lemma measurableSet_unitCube (m : Fin (Module.finrank ℝ E) → ℤ) :
    MeasurableSet (unitCube (E := E) m) :=
  measurableSet_coordBox (fun i ↦ (m i : ℝ)) (fun i ↦ (m i : ℝ) + 1)

private lemma measurableSet_expandedCube (m : Fin (Module.finrank ℝ E) → ℤ) :
    MeasurableSet (expandedCube (E := E) m) :=
  measurableSet_coordBox (fun i ↦ (m i : ℝ) - 1) (fun i ↦ (m i : ℝ) + 2)

private lemma volume_unitCube (m : Fin (Module.finrank ℝ E) → ℤ) :
    volume (unitCube (E := E) m) = 1 := by
  let b := stdOrthonormalBasis ℝ E
  have hmp : MeasurePreserving (fun x : E ↦ (b.repr x).ofLp) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (Module.finrank ℝ E))).comp
      (LinearIsometryEquiv.measurePreserving b.repr)
  have hpre : unitCube (E := E) m =
      (fun x : E ↦ (b.repr x).ofLp) ⁻¹' (univ.pi fun i ↦ Ico (m i : ℝ) ((m i : ℝ) + 1)) := by
    ext x; simp [unitCube, b]
  rw [hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]

private lemma tsum_setLIntegral_expandedCube (h : E → ℝ≥0∞) :
    (∑' m : Fin (Module.finrank ℝ E) → ℤ, ∫⁻ u in expandedCube (E := E) m, h u) =
      (3 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ u : E, h u := by
  let κ := Fin (Module.finrank ℝ E) → Finset.Icc (-1 : ℤ) 1
  have hdecomp : ∀ m : Fin (Module.finrank ℝ E) → ℤ,
      ∫⁻ u in expandedCube (E := E) m, h u =
        ∑ k : κ, ∫⁻ u in unitCube (E := E) (fun i ↦ m i + (k i : ℤ)), h u := fun m ↦ by
    have hdisj : Pairwise
        (Function.onFun Disjoint fun k : κ ↦ unitCube (E := E) (fun i ↦ m i + (k i : ℤ))) :=
      fun k₁ k₂ hne ↦ pairwise_disjoint_unitCube (E := E) fun heq ↦
        hne (funext fun i ↦ Subtype.ext (Int.add_left_cancel (congr_fun heq i)))
    rw [expandedCube_eq_iUnion_unitCube m,
      lintegral_iUnion (fun _ ↦ measurableSet_unitCube _) hdisj, tsum_fintype]
  simp_rw [hdecomp]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  have hshift : ∀ k : κ,
      (∑' m : Fin (Module.finrank ℝ E) → ℤ,
        ∫⁻ u in unitCube (E := E) (fun i ↦ m i + (k i : ℤ)), h u) = ∫⁻ u : E, h u := fun k ↦ by
    have heq : (∑' m : Fin (Module.finrank ℝ E) → ℤ,
        ∫⁻ u in unitCube (E := E) (fun i ↦ m i + (k i : ℤ)), h u) =
        ∑' m : Fin (Module.finrank ℝ E) → ℤ, ∫⁻ u in unitCube (E := E) m, h u :=
      (Equiv.addRight (fun i ↦ (k i : ℤ))).tsum_eq (fun m ↦ ∫⁻ u in unitCube (E := E) m, h u)
    rw [heq, ← lintegral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube (E := E)),
      iUnion_unitCube, Measure.restrict_univ]
  have hcard : Fintype.card κ = 3 ^ Module.finrank ℝ E := by simp [κ]
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

private lemma eBilinearBallAvg_le_lconvolution_two_smul (R : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBallAvg R f g x ≤ (f ⋆ₗ[volume] g) ((2 : ℝ) • x) := by
  rw [eBilinearBallAvg_def, lconvolution_def]
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  have hmp : MeasurePreserving (fun u : E ↦ x - u) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  rw [← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
  refine lintegral_congr fun u ↦ ?_
  rw [sub_sub_cancel, show x + (x - u) = -u + (2 : ℝ) • x by rw [two_smul]; abel]

private lemma eLpNorm_eBilinearBallAvg_one_le {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr_le : r ≤ 1)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (eBilinearBallAvg 1 f g) r volume ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / r.toReal)) *
        eLpNorm f p volume * eLpNorm g q volume := by
  set d := Module.finrank ℝ E
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr_inv_ge1 : 1 ≤ r⁻¹ := ENNReal.one_le_inv.mpr hr_le
  have hr_inv_ne_top : r⁻¹ ≠ ∞ := hpqr ▸
    ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp0, ENNReal.inv_ne_top.mpr hq0⟩
  have hr0 : r ≠ 0 := fun h ↦ hr_inv_ne_top (by simp [h])
  have hr_inv_ne0 : r⁻¹ ≠ 0 := hpqr ▸ add_ne_zero.mpr (.inl (ENNReal.inv_ne_zero.mpr hptop))
  have hrtop : r ≠ ∞ := fun h ↦ hr_inv_ne0 (by simp [h])
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hpqr_real : 1 / p.toReal + 1 / q.toReal = 1 / r.toReal := by
    have h := congr_arg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    simpa only [one_div] using h
  set s : ℝ≥0∞ := (r⁻¹ - 1)⁻¹
  have hs_inv : s⁻¹ = r⁻¹ - 1 := inv_inv (r⁻¹ - 1)
  have hpqs : p⁻¹ + q⁻¹ = 1 + s⁻¹ := by
    rw [hs_inv, hpqr, add_comm, tsub_add_cancel_of_le hr_inv_ge1]
  have hs1 : 1 ≤ s := ENNReal.inv_le_one.mp <| hs_inv ▸ tsub_le_iff_right.mpr
    (hpqr ▸ add_le_add (ENNReal.inv_le_one.mpr hp1) (ENNReal.inv_le_one.mpr hq1))
  have hrs : r ≤ s := hr_le.trans hs1
  let fm : (Fin d → ℤ) → E → ℝ≥0∞ := fun m ↦ (expandedCube m).indicator f
  let gm : (Fin d → ℤ) → E → ℝ≥0∞ := fun m ↦ (expandedCube m).indicator g
  have hcube : ∀ m : Fin d → ℤ,
      ∫⁻ x in unitCube (E := E) m, (eBilinearBallAvg 1 f g x) ^ r.toReal ≤
        (eLpNorm (fm m) p volume) ^ r.toReal * (eLpNorm (gm m) q volume) ^ r.toReal := fun m ↦ by
    have hfm : Measurable (fm m) := hf.indicator (measurableSet_expandedCube m)
    have hgm : Measurable (gm m) := hg.indicator (measurableSet_expandedCube m)
    let Hm : E → ℝ≥0∞ := fun x ↦ ((fm m) ⋆ₗ[volume] (gm m)) ((2 : ℝ) • x)
    have hHm_ae : AEMeasurable Hm volume := by
      have heq : ((fm m) ⋆ₗ[volume] (gm m)) = fun x ↦ ∫⁻ y : E, fm m y * gm m (-y + x) := by
        ext x; rw [lconvolution_def]
      have hconv_meas : Measurable ((fm m) ⋆ₗ[volume] (gm m)) := by
        rw [heq]
        exact ((hfm.comp measurable_snd).mul
          (hgm.comp (measurable_snd.neg.add measurable_fst))).lintegral_prod_right'
      exact (hconv_meas.comp (measurable_const.smul measurable_id)).aemeasurable
    have hB_ae : AEStronglyMeasurable (eBilinearBallAvg 1 f g)
        (volume.restrict (unitCube (E := E) m)) :=
      (aemeasurable_eBilinearBallAvg 1 hf.aemeasurable
        hg.aemeasurable).aestronglyMeasurable.restrict
    have hle_pt : ∀ᵐ x ∂(volume.restrict (unitCube (E := E) m)),
        ‖eBilinearBallAvg 1 f g x‖ₑ ≤ ‖Hm x‖ₑ := by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube m)] with x hx
      simp only [eNorm_eq_self]
      refine (?_ : eBilinearBallAvg 1 f g x = eBilinearBallAvg 1 (fm m) (gm m) x).trans_le
        (eBilinearBallAvg_le_lconvolution_two_smul 1 (fm m) (gm m) x)
      rw [eBilinearBallAvg_def, eBilinearBallAvg_def]
      refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      obtain ⟨hxy1, hxy2⟩ := sub_add_mem_expandedCube_of_mem_unitCube hx hy
      dsimp only [fm, gm]; rw [indicator_of_mem hxy1, indicator_of_mem hxy2]
    have hstep1 : eLpNorm (eBilinearBallAvg 1 f g) r (volume.restrict (unitCube (E := E) m)) ≤
        eLpNorm (fm m) p volume * eLpNorm (gm m) q volume := by
      calc eLpNorm (eBilinearBallAvg 1 f g) r (volume.restrict (unitCube (E := E) m))
          ≤ eLpNorm Hm r (volume.restrict (unitCube (E := E) m)) :=
            eLpNorm_mono_eNorm_ae hB_ae hle_pt
        _ ≤ eLpNorm Hm s (volume.restrict (unitCube (E := E) m)) *
              (volume.restrict (unitCube (E := E) m) univ) ^ (1 / r.toReal - 1 / s.toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrs hHm_ae.aestronglyMeasurable.restrict
        _ = eLpNorm Hm s (volume.restrict (unitCube (E := E) m)) := by
            rw [Measure.restrict_apply_univ, volume_unitCube m, ENNReal.one_rpow, mul_one]
        _ ≤ eLpNorm Hm s volume := eLpNorm_mono_measure Hm Measure.restrict_le_self
        _ ≤ eLpNorm ((fm m) ⋆ₗ[volume] (gm m)) s volume := by
            have hdil := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E))
              ((fm m) ⋆ₗ[volume] (gm m)) (r := (2 : ℝ)⁻¹) (by norm_num) s
            simp only [inv_inv, abs_inv, abs_of_pos (zero_lt_two' ℝ)] at hdil
            change eLpNorm (fun x ↦ ((fm m) ⋆ₗ[volume] (gm m)) ((2 : ℝ) • x)) s volume ≤ _
            rw [hdil]
            have hle1 : ENNReal.ofReal (((2 : ℝ)⁻¹) ^ ((d : ℝ) / s.toReal)) ≤ 1 :=
              ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
                (Real.rpow_le_one (by positivity) (by norm_num) (by positivity))
            exact (mul_le_mul_of_nonneg_right hle1 bot_le).trans_eq (one_mul _)
        _ ≤ eLpNorm (fm m) p volume * eLpNorm (gm m) q volume :=
            eLpNorm_lconvolution_le hp1 hq1 hpqs hfm.aemeasurable hgm.aemeasurable
    have hlhs : ∫⁻ x in unitCube (E := E) m, (eBilinearBallAvg 1 f g x) ^ r.toReal =
        (eLpNorm (eBilinearBallAvg 1 f g) r (volume.restrict (unitCube (E := E) m))) ^
          r.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hB_ae, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]; simp
    rw [hlhs, ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    exact ENNReal.rpow_le_rpow hstep1 hr_pos.le
  set P : ℝ := p.toReal / r.toReal; set Q : ℝ := q.toReal / r.toReal
  have hP_gt1 : 1 < P := (one_lt_div hr_pos).mpr <|
    (one_div_lt_one_div hp_pos hr_pos).mp (by linarith [one_div_pos.mpr hq_pos])
  have hPQ : P.HolderConjugate Q := Real.holderConjugate_iff.mpr ⟨hP_gt1, by
    dsimp only [P, Q]
    calc (p.toReal / r.toReal)⁻¹ + (q.toReal / r.toReal)⁻¹
        = r.toReal * (1 / p.toReal + 1 / q.toReal) := by field_simp
      _ = 1 := by rw [hpqr_real, mul_one_div_cancel hr_pos.ne']⟩
  let A : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ (eLpNorm (fm m) p volume) ^ r.toReal
  let B : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ (eLpNorm (gm m) q volume) ^ r.toReal
  have hsum_pow : ∀ {u : E → ℝ≥0∞} (hu : Measurable u) {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞),
      (∑' m : Fin d → ℤ,
        ((eLpNorm ((expandedCube m).indicator u) t volume) ^ r.toReal) ^ (t.toReal / r.toReal)) =
        (3 : ℝ≥0∞) ^ d * (eLpNorm u t volume) ^ t.toReal := by
    intro u hu t ht0 httop
    have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 httop
    have hterm : ∀ m : Fin d → ℤ,
        ((eLpNorm ((expandedCube m).indicator u) t volume) ^ r.toReal) ^ (t.toReal / r.toReal) =
          ∫⁻ x in expandedCube (E := E) m, u x ^ t.toReal := fun m ↦ by
      have hum : AEStronglyMeasurable ((expandedCube m).indicator u) volume :=
        (hu.indicator (measurableSet_expandedCube m)).aestronglyMeasurable
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr_pos.ne',
        eLpNorm_eq_lintegral_rpow_eNorm_toReal ht0 httop hum, ← ENNReal.rpow_mul,
        one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one,
        ← lintegral_indicator (measurableSet_expandedCube m)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ expandedCube m <;> simp [hx, ht_pos]
    simp_rw [hterm]
    rw [tsum_setLIntegral_expandedCube,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal ht0 httop hu.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one]
    simp [d]
  have hholder : (∑' m : Fin d → ℤ, A m * B m) ≤
      (3 : ℝ≥0∞) ^ d * (eLpNorm f p volume) ^ r.toReal * (eLpNorm g q volume) ^ r.toReal := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (Fin d → ℤ)) hPQ
      (f := A) (g := B) (measurable_of_countable A).aemeasurable
      (measurable_of_countable B).aemeasurable
    simp only [Pi.mul_apply, lintegral_count] at hh
    rw [hsum_pow hf hp0 hptop, hsum_pow hg hq0 hqtop] at hh
    refine hh.trans_eq ?_
    have h1P : 0 < 1 / P := one_div_pos.mpr (zero_lt_one.trans hP_gt1)
    have h1Q : 0 < 1 / Q := one_div_pos.mpr hPQ.symm.pos
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1P.le, ENNReal.mul_rpow_of_nonneg _ _ h1Q.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p.toReal * (1 / P) = r.toReal by dsimp [P]; field_simp,
      show q.toReal * (1 / Q) = r.toReal by dsimp [Q]; field_simp]
    have hPQ1 : 1 / P + 1 / Q = 1 := by simpa [one_div] using hPQ.inv_add_inv_eq_one
    calc ((3 : ℝ≥0∞) ^ d) ^ (1 / P) * (eLpNorm f p volume) ^ r.toReal *
          (((3 : ℝ≥0∞) ^ d) ^ (1 / Q) * (eLpNorm g q volume) ^ r.toReal)
        = (((3 : ℝ≥0∞) ^ d) ^ (1 / P) * ((3 : ℝ≥0∞) ^ d) ^ (1 / Q)) *
            (eLpNorm f p volume) ^ r.toReal * (eLpNorm g q volume) ^ r.toReal := by ring
      _ = (3 : ℝ≥0∞) ^ d * (eLpNorm f p volume) ^ r.toReal *
            (eLpNorm g q volume) ^ r.toReal := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1P.le h1Q.le, hPQ1, ENNReal.rpow_one]
  have htot : ∫⁻ x : E, (eBilinearBallAvg 1 f g x) ^ r.toReal ≤
      (3 : ℝ≥0∞) ^ d * (eLpNorm f p volume) ^ r.toReal * (eLpNorm g q volume) ^ r.toReal := by
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← iUnion_unitCube,
      lintegral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube (E := E))]
    exact (Summable.tsum_le_tsum hcube CompleteLattice.summable CompleteLattice.summable).trans
      hholder
  have hB_tot : AEStronglyMeasurable (eBilinearBallAvg 1 f g) volume :=
    (aemeasurable_eBilinearBallAvg 1 hf.aemeasurable hg.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hB_tot]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow htot (one_div_pos.mpr hr_pos).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one,
    ENNReal.rpow_one]
  congr 2
  have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ (d : ℝ)) := by
    rw [Real.rpow_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [h3, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_one_div]

/-- **Localized sub-`L^1` ball-average estimate:** for `1 ≤ p, q < ∞`, `1 / p + 1 / q = 1 / r`,
and `r ≤ 1`, there exists `C > 0` depending only on `dim E` and `r` such that for every `R > 0`
and all a.e.-measurable `f, g : E → ℝ≥0∞`,
`eLpNorm (eBilinearBallAvg R f g) r volume ≤ ofReal (C * R^{dim E}) * ‖f‖_{L^p} * ‖g‖_{L^q}`. -/
theorem exists_eLpNorm_eBilinearBallAvg_le {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr_le : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm (eBilinearBallAvg R f g) r volume ≤
        ENNReal.ofReal (C * R ^ (Module.finrank ℝ E : ℝ)) *
          eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set C : ℝ := (3 : ℝ) ^ (d / r.toReal)
  refine ⟨C, by positivity, fun R hR f g hf hg ↦ ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hpqr_real : d / p.toReal + d / q.toReal = d / r.toReal := by
    have h := congr_arg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    calc d / p.toReal + d / q.toReal = d * ((p.toReal)⁻¹ + (q.toReal)⁻¹) := by ring
      _ = d / r.toReal := by rw [h]; ring
  set f₀ := hf.mk f; set g₀ := hg.mk g
  rw [eLpNorm_congr_ae (eBilinearBallAvg_congr_ae R hf.ae_eq_mk hg.ae_eq_mk),
    eLpNorm_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hg.ae_eq_mk]
  let fR : E → ℝ≥0∞ := fun u ↦ f₀ (R • u)
  let gR : E → ℝ≥0∞ := fun v ↦ g₀ (R • v)
  have hfR : Measurable fR := hf.measurable_mk.comp (measurable_const.smul measurable_id)
  have hgR : Measurable gR := hg.measurable_mk.comp (measurable_const.smul measurable_id)
  have hscale : ∀ x : E,
      eBilinearBallAvg R f₀ g₀ (R • x) =
        ENNReal.ofReal (R ^ d) * eBilinearBallAvg 1 fR gR x := fun x ↦ by
    let H : E → ℝ≥0∞ := (ball (0 : E) 1).indicator fun z ↦ fR (x - z) * gR (x + z)
    have hH : Measurable H :=
      ((hfR.comp (measurable_const.sub measurable_id)).mul
        (hgR.comp (measurable_const.add measurable_id))).indicator measurableSet_ball
    have hdil := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E)) H (r := R) hR.ne' 1
    have hHR : Measurable (fun y : E ↦ H (R⁻¹ • y)) := hH.comp (measurable_const.smul measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.coe_ne_top
        hHR.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.coe_ne_top
        hH.aestronglyMeasurable] at hdil
    simp only [ENNReal.toReal_one, div_one, abs_of_pos hR, eNorm_eq_self, ENNReal.rpow_one] at hdil
    rw [eBilinearBallAvg_def, ← lintegral_indicator measurableSet_ball,
      eBilinearBallAvg_def, ← lintegral_indicator measurableSet_ball, ← hdil]
    refine lintegral_congr fun y ↦ ?_
    have hmem : y ∈ ball (0 : E) R ↔ R⁻¹ • y ∈ ball (0 : E) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
        inv_mul_lt_iff₀ hR, mul_one]
    by_cases hy : y ∈ ball (0 : E) R
    · dsimp only [H, fR, gR]
      rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy), smul_sub, smul_add,
        smul_inv_smul₀ hR.ne']
    · dsimp only [H]
      rw [indicator_of_notMem hy, indicator_of_notMem fun h ↦ hy (hmem.mpr h)]
  have hdil_B := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E))
    (eBilinearBallAvg R f₀ g₀) (r := R⁻¹) (inv_ne_zero hR.ne') r
  have hdil_f := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E))
    f₀ (r := R⁻¹) (inv_ne_zero hR.ne') p
  have hdil_g := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E))
    g₀ (r := R⁻¹) (inv_ne_zero hR.ne') q
  simp only [inv_inv, abs_inv, abs_of_pos hR] at hdil_B hdil_f hdil_g
  have hlhs_eq : eLpNorm (fun x ↦ eBilinearBallAvg R f₀ g₀ (R • x)) r volume =
      ENNReal.ofReal (R ^ d) * eLpNorm (eBilinearBallAvg 1 fR gR) r volume := by
    simp_rw [hscale]
    exact eLpNorm_const_mul_ennreal
      (aemeasurable_eBilinearBallAvg 1 hfR.aemeasurable hgR.aemeasurable).aestronglyMeasurable
  rw [hlhs_eq] at hdil_B
  have hunit := eLpNorm_eBilinearBallAvg_one_le hp1 hptop hq1 hqtop hpqr hr_le hfR hgR
  have hpos_r : 0 < R ^ (d / r.toReal) := Real.rpow_pos_of_pos hR _
  have hinv_r : ENNReal.ofReal (R ^ (d / r.toReal)) *
      ENNReal.ofReal (R⁻¹ ^ (d / r.toReal)) = 1 := by
    rw [← ENNReal.ofReal_mul hpos_r.le, Real.inv_rpow hR.le, mul_inv_cancel₀ hpos_r.ne',
      ENNReal.ofReal_one]
  calc eLpNorm (eBilinearBallAvg R f₀ g₀) r volume
      = ENNReal.ofReal (R ^ (d / r.toReal)) *
          (ENNReal.ofReal (R⁻¹ ^ (d / r.toReal)) *
            eLpNorm (eBilinearBallAvg R f₀ g₀) r volume) := by
        rw [← mul_assoc, hinv_r, one_mul]
    _ = ENNReal.ofReal (R ^ (d / r.toReal)) *
          (ENNReal.ofReal (R ^ d) * eLpNorm (eBilinearBallAvg 1 fR gR) r volume) := by
        rw [← hdil_B]
    _ ≤ ENNReal.ofReal (R ^ (d / r.toReal)) *
          (ENNReal.ofReal (R ^ d) *
            (ENNReal.ofReal C * eLpNorm fR p volume * eLpNorm gR q volume)) := by gcongr
    _ = ENNReal.ofReal (C * R ^ d) * eLpNorm f₀ p volume * eLpNorm g₀ q volume := by
        rw [show eLpNorm fR p volume = _ from hdil_f, show eLpNorm gR q volume = _ from hdil_g]
        have hcoeff :
            ENNReal.ofReal (R ^ (d / r.toReal)) * ENNReal.ofReal (R ^ d) * ENNReal.ofReal C *
              ENNReal.ofReal (R⁻¹ ^ (d / p.toReal)) * ENNReal.ofReal (R⁻¹ ^ (d / q.toReal)) =
              ENNReal.ofReal (C * R ^ d) := by
          repeat rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.inv_rpow hR.le, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
            ← Real.rpow_neg hR.le]
          calc R ^ (d / r.toReal) * R ^ d * C * R ^ (-(d / p.toReal)) * R ^ (-(d / q.toReal))
              = C * (R ^ d * (R ^ (d / r.toReal) * R ^ (-(d / p.toReal)) *
                  R ^ (-(d / q.toReal)))) := by ring
            _ = C * (R ^ d * R ^ (d / r.toReal + -(d / p.toReal) + -(d / q.toReal))) := by
                rw [← Real.rpow_add hR, ← Real.rpow_add hR]
            _ = C * R ^ d := by
                rw [show d / r.toReal + -(d / p.toReal) + -(d / q.toReal) = 0 by linarith,
                  Real.rpow_zero, mul_one]
        rw [← hcoeff]; ring

/-- Real-valued localized sub-`L^1` ball-average estimate corresponding to
`exists_eLpNorm_eBilinearBallAvg_le`. -/
theorem exists_eLpNorm_bilinearBallAvg_le {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr_le : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBallAvg R f g) r volume ≤
        ENNReal.ofReal (C * R ^ (Module.finrank ℝ E : ℝ)) *
          eLpNorm f p volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_eBilinearBallAvg_le (E := E)
    hp1 hptop hq1 hqtop hpqr hr_le
  refine ⟨C, hC, fun R hR f g hf hg ↦ ?_⟩
  have hle : eLpNorm (bilinearBallAvg R f g) r volume ≤
      eLpNorm (eBilinearBallAvg R (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)) r volume :=
    eLpNorm_mono_eNorm (aestronglyMeasurable_bilinearBallAvg R hf hg) fun x ↦ by
      simpa using enorm_bilinearBallAvg_le_eBilinearBallAvg R f g x
  refine hle.trans ((hbound R hR _ _ hf.eNorm hg.eNorm).trans_eq ?_)
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]

end CubePartition

/-! ### Dyadic Shell Decomposition Weights and Series Summability -/

/-- **Dyadic shell weight** controlling `G_s` on the annulus `{2^{-k - 1} ≤ ‖y‖ < 2^{-k}}`:
Riesz weight `2^{(k + 1)(d - s)}` on near-field shells `k ≥ 0` and exponential weight
`exp (-2^{-k} / 4)` on far-field shells `k < 0`. -/
def dyadicBesselWeight (d s : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (2 : ℝ) ^ (((k : ℝ) + 1) * (d - s))
  else Real.exp (-(2 : ℝ) ^ (-(k : ℝ)) / 4)

/-- Definitional formula for `dyadicBesselWeight`. -/
theorem dyadicBesselWeight_def (d s : ℝ) (k : ℤ) :
    dyadicBesselWeight d s k =
      if 0 ≤ k then (2 : ℝ) ^ (((k : ℝ) + 1) * (d - s))
      else Real.exp (-(2 : ℝ) ^ (-(k : ℝ)) / 4) := by rfl

/-- Near-field (`k ≥ 0`) Riesz branch of `dyadicBesselWeight`. -/
theorem dyadicBesselWeight_of_nonneg (d s : ℝ) {k : ℤ} (hk : 0 ≤ k) :
    dyadicBesselWeight d s k = (2 : ℝ) ^ (((k : ℝ) + 1) * (d - s)) := by
  rw [dyadicBesselWeight_def]; split_ifs; rfl

/-- Far-field (`k < 0`) exponential branch of `dyadicBesselWeight`. -/
theorem dyadicBesselWeight_of_neg (d s : ℝ) {k : ℤ} (hk : k < 0) :
    dyadicBesselWeight d s k = Real.exp (-(2 : ℝ) ^ (-(k : ℝ)) / 4) := by
  rw [dyadicBesselWeight_def]; split_ifs with h
  · omega
  · rfl

/-- Strict positivity of `dyadicBesselWeight`. -/
theorem dyadicBesselWeight_pos (d s : ℝ) (k : ℤ) : 0 < dyadicBesselWeight d s k := by
  rw [dyadicBesselWeight_def]; split_ifs <;> positivity

/-- **Summability of the `θ`-power dyadic shell series:** for `s > 0` and `θ > 0`,
`∑_{k ∈ ℤ} (dyadicBesselWeight d s k * 2^{-k d})^θ < ∞`. -/
theorem summable_dyadicBesselWeight_mul_rpow {d s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    Summable (fun k : ℤ ↦ (dyadicBesselWeight d s k * (2 : ℝ) ^ (-(k : ℝ) * d)) ^ θ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hpos : (fun n : ℕ ↦
        (dyadicBesselWeight d s (n : ℤ) * (2 : ℝ) ^ (-((n : ℤ) : ℝ) * d)) ^ θ) =
        fun n : ℕ ↦ (2 : ℝ) ^ ((d - s) * θ) * ((2 : ℝ) ^ (-s * θ)) ^ n := by
      ext n
      rw [dyadicBesselWeight_of_nonneg d s (Nat.cast_nonneg n), Int.cast_natCast,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    rw [hpos]
    exact Summable.mul_left _ (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hθ)))
  · rw [← summable_nat_add_iff 1]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set c : ℝ := (Real.log 2) ^ 2 / 16
    have hc : 0 < c := by positivity
    set M : ℕ := ⌈(d * Real.log 2 + 1) / c⌉₊
    rw [← summable_nat_add_iff M]
    have hdom : Summable (fun j : ℕ ↦ (Real.exp (-θ)) ^ (j + M + 1)) := by
      simp_rw [pow_add]
      exact Summable.mul_right _ (Summable.mul_right _
        (summable_geometric_of_lt_one (by positivity)
          (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ))))
    refine Summable.of_nonneg_of_le
      (fun j ↦ by have := (dyadicBesselWeight_pos d s (-((j + M + 1 : ℕ) : ℤ))).le; positivity)
      (fun j ↦ ?_) hdom
    set m : ℕ := j + M + 1
    set k : ℤ := -(m : ℤ)
    have hmc : d * Real.log 2 + 1 ≤ (m : ℝ) * c :=
      (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (by exact_mod_cast (show M ≤ m by omega)))
    have h2m : 4 * c * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m : ℝ) := by
      have hexp1 : (m : ℝ) * Real.log 2 / 2 ≤ Real.exp ((m : ℝ) * Real.log 2 / 2) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hsq : ((m : ℝ) * Real.log 2 / 2) ^ 2 ≤ (Real.exp ((m : ℝ) * Real.log 2 / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp1 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((m : ℝ) * Real.log 2 / 2) =
        Real.log 2 * (m : ℝ) by ring, ← Real.rpow_def_of_pos zero_lt_two] at hsq
      exact (le_of_eq (by dsimp only [c]; ring)).trans hsq
    have hexp_bound : -(2 : ℝ) ^ (m : ℝ) / 4 + Real.log 2 * ((m : ℝ) * d) ≤ -(m : ℝ) := by
      have hquad := mul_le_mul_of_nonneg_left hmc (Nat.cast_nonneg m)
      linarith
    have hk_neg : k < 0 := by dsimp only [k]; exact neg_neg_of_pos (Nat.cast_pos.mpr (by omega))
    have hk_cast : -(k : ℝ) = (m : ℝ) := by dsimp only [k]; push_cast; ring
    have hbase : dyadicBesselWeight d s k * (2 : ℝ) ^ (-(k : ℝ) * d) ≤ Real.exp (-(m : ℝ)) := by
      rw [dyadicBesselWeight_of_neg d s hk_neg, hk_cast,
        Real.rpow_def_of_pos zero_lt_two ((m : ℝ) * d), ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_bound
    have hdw_m := (dyadicBesselWeight_pos d s k).le
    calc (dyadicBesselWeight d s k * (2 : ℝ) ^ (-(k : ℝ) * d)) ^ θ
        ≤ (Real.exp (-(m : ℝ))) ^ θ := Real.rpow_le_rpow (by positivity) hbase hθ.le
      _ = (Real.exp (-θ)) ^ m := by rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring

end Papers.arxiv_2603_15962
