module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Path

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Geometric Braids and Configuration-Space Dynamical Systems

Formalization of smooth geometric braids in `ℝ³`, their downward horizontal cross-section
dynamical systems in ordered and unordered planar configuration spaces, and isotopy invariance
up to path homotopy (`main-en.tex` Sections 1.1 and 1.3).

## Main declarations

- `Papers.arxiv_2606_20473.planePt`, `Papers.arxiv_2606_20473.spacePt`,
  `Papers.arxiv_2606_20473.stdConfig`, `Papers.arxiv_2606_20473.stdUnorderedConfig`:
  canonical Euclidean planar/spatial coordinate helpers and the standard collinear basepoints
  `(1, 0), ..., (n, 0)` in `ℝ²`.
- `Papers.arxiv_2606_20473.clampUnit`, `Papers.arxiv_2606_20473.continuous_clampUnit`:
  projection from `ℝ` onto `unitInterval` with `fun_prop` continuity support.
- `Papers.arxiv_2606_20473.SmoothBraid`, `Papers.arxiv_2606_20473.SmoothBraid.zCoord`,
  `Papers.arxiv_2606_20473.SmoothBraid.zHomeomorph`,
  `Papers.arxiv_2606_20473.SmoothBraid.toConfigPath`,
  `Papers.arxiv_2606_20473.SmoothBraid.toUnorderedConfigLoop`: smooth `n`-strand braids
  and their cross-section paths in ordered and unordered planar configuration space.
- `Papers.arxiv_2606_20473.SmoothBraidIsotopy`: isotopy of smooth braids, equivalence
  properties, permutation invariance, and induced path homotopies.

## Source correspondence

- `main-en.tex`:
  - Section 1.1 (`L90--114`): `SmoothBraid`.
  - Section 1.3 (`L127--147`): `SmoothBraid.toConfigPath`, `SmoothBraid.toUnorderedConfigLoop`,
    `SmoothBraidIsotopy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20473

open Topology PaperLib.Topology
open scoped ContDiff

/-! ### 1. Planar and Spatial Coordinates -/

section Coordinates

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Definitional unfolding of `planePt`. -/
lemma planePt_def (x y : ℝ) :
    planePt x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by
  unfold planePt; rfl

@[simp] lemma planePt_zero (x y : ℝ) : planePt x y 0 = x := by rw [planePt_def]; rfl
@[simp] lemma planePt_one (x y : ℝ) : planePt x y 1 = y := by rw [planePt_def]; rfl

/-- Construct a point `(x, y, z)` in Euclidean 3-space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spacePt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

/-- Definitional unfolding of `spacePt`. -/
lemma spacePt_def (x y z : ℝ) :
    spacePt x y z = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] := by
  unfold spacePt; rfl

@[simp] lemma spacePt_zero (x y z : ℝ) : spacePt x y z 0 = x := by rw [spacePt_def]; rfl
@[simp] lemma spacePt_one (x y z : ℝ) : spacePt x y z 1 = y := by rw [spacePt_def]; rfl
@[simp] lemma spacePt_two (x y z : ℝ) : spacePt x y z 2 = z := by rw [spacePt_def]; rfl

/-- Continuity of planar coordinate construction `planePt`. -/
@[fun_prop]
lemma continuous_planePt {Z : Type*} [TopologicalSpace Z] {fx fy : Z → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun z ↦ planePt (fx z) (fy z)) := by
  rw [show (fun z ↦ planePt (fx z) (fy z)) =
      fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![fx z, fy z] from
      funext fun z ↦ planePt_def _ _]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> simpa using ‹_›

/-- Smoothness (`C^∞`) of spatial coordinate construction `spacePt`. -/
lemma contDiff_spacePt {fx fy fz : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ fx) (hy : ContDiff ℝ ∞ fy) (hz : ContDiff ℝ ∞ fz) :
    ContDiff ℝ ∞ (fun t ↦ spacePt (fx t) (fy t) (fz t)) := by
  rw [show (fun t ↦ spacePt (fx t) (fy t) (fz t)) =
      fun t ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![fx t, fy t, fz t] from
      funext fun t ↦ spacePt_def _ _ _]
  refine ContDiff.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff (n := ∞))
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Standard planar basepoint configuration placing point `k : Fin n` at `((k : ℝ) + 1, 0)`. -/
noncomputable def stdConfig (n : ℕ) :
    OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n) where
  toFun k := planePt ((k : ℝ) + 1) 0
  injective' a b h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [planePt_zero] at h0
    exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = b))

@[simp] lemma stdConfig_apply (n : ℕ) (k : Fin n) :
    stdConfig n k = planePt ((k : ℝ) + 1) 0 := by
  unfold stdConfig; rfl

/-- Standard unordered planar basepoint configuration `{ (1, 0), ..., (n, 0) }`. -/
noncomputable def stdUnorderedConfig (n : ℕ) :
    UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n) :=
  UnorderedConfigurationSpace.mk (stdConfig n)

/-- Definitional unfolding of `stdUnorderedConfig`. -/
lemma stdUnorderedConfig_def (n : ℕ) :
    stdUnorderedConfig n = UnorderedConfigurationSpace.mk (stdConfig n) := by
  unfold stdUnorderedConfig; rfl

end Coordinates

/-! ### 2. Unit-Interval Clamping -/

section ClampUnit

/-- Clamp a real number onto `unitInterval = Set.Icc (0 : ℝ) 1`. -/
noncomputable def clampUnit (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

/-- Definitional unfolding of `clampUnit`. -/
lemma clampUnit_def (x : ℝ) : clampUnit x = Set.projIcc 0 1 zero_le_one x := by
  unfold clampUnit; rfl

/-- Continuity of `clampUnit`. -/
@[fun_prop]
lemma continuous_clampUnit : Continuous clampUnit := by
  rw [show clampUnit = Set.projIcc (0 : ℝ) 1 zero_le_one from funext clampUnit_def]
  exact continuous_projIcc

/-- Continuity of `clampUnit` composed with a continuous real-valued map. -/
@[fun_prop]
lemma continuous_clampUnit_comp {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ}
    (hf : Continuous f) : Continuous (fun z ↦ clampUnit (f z)) :=
  continuous_clampUnit.comp hf

@[simp] lemma clampUnit_zero : clampUnit 0 = 0 := by
  rw [clampUnit_def]; exact Set.projIcc_of_mem zero_le_one unitInterval.zero_mem

@[simp] lemma clampUnit_one : clampUnit 1 = 1 := by
  rw [clampUnit_def]; exact Set.projIcc_of_mem zero_le_one unitInterval.one_mem

/-- `clampUnit` acts as the identity on points inside `unitInterval`. -/
lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ unitInterval) : clampUnit x = ⟨x, hx⟩ := by
  rw [clampUnit_def]; exact Set.projIcc_of_mem zero_le_one hx

/-- `clampUnit` evaluates to `0` on nonpositive real numbers. -/
lemma clampUnit_of_le_zero {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 := by
  rw [clampUnit_def]; exact Set.projIcc_of_le_left zero_le_one hx

/-- `clampUnit` evaluates to `1` on real numbers `≥ 1`. -/
lemma clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit_def]; exact Set.projIcc_of_right_le zero_le_one hx

end ClampUnit

/-! ### 3. Smooth Geometric Braids and Dynamical Systems -/

section SmoothBraids

/-- A smooth `n`-strand geometric braid in `ℝ³` (`main-en.tex` Section 1.1): `n` pairwise
non-intersecting `C^∞` strands connecting `(k + 1, 0, 1)` to `(σ k + 1, 0, 0)` whose
`Oz`-projections restrict to strictly monotone diffeomorphisms from `[0, 1]` onto `[0, 1]`. -/
@[ext]
structure SmoothBraid (n : ℕ) where
  /-- Parametrization of the `n` strands in `ℝ³`. -/
  strand : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Underlying permutation sending top index `k` to bottom index `perm k`. -/
  perm : Equiv.Perm (Fin n)
  /-- Smoothness (`C^∞`) of each strand parametrization. -/
  smooth : ∀ i, ContDiff ℝ ∞ (strand i)
  /-- Strands are pairwise disjoint on `[0, 1]`. -/
  disjoint : ∀ i j, i ≠ j →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, strand i t ≠ strand j s
  /-- Upper endpoint condition on `{y = 0, z = 1}` at `t = 0`. -/
  start_eq : ∀ i, strand i 0 = spacePt ((i : ℝ) + 1) 0 1
  /-- Lower endpoint condition on `{y = 0, z = 0}` at `t = 1`. -/
  end_eq : ∀ i, strand i 1 = spacePt ((perm i : ℝ) + 1) 0 0
  /-- Strict monotonicity (`dz/dt < 0`) ensuring `Oz`-projection is a diffeomorphism
  `[0, 1] → [0, 1]`. -/
  z_deriv_neg : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun s ↦ strand i s 2) t < 0

namespace SmoothBraid

variable {n : ℕ}

/-- The `z`-coordinate projection of the `i`-th strand of a smooth braid. -/
noncomputable def zCoord (B : SmoothBraid n) (i : Fin n) (t : ℝ) : ℝ := B.strand i t 2

/-- Definitional unfolding of `SmoothBraid.zCoord`. -/
lemma zCoord_def (B : SmoothBraid n) (i : Fin n) (t : ℝ) : B.zCoord i t = B.strand i t 2 := by
  unfold zCoord; rfl

/-- Smoothness (`C^∞`) of `SmoothBraid.zCoord`. -/
lemma contDiff_zCoord (B : SmoothBraid n) (i : Fin n) : ContDiff ℝ ∞ (B.zCoord i) := by
  rw [show B.zCoord i = fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (B.strand i t) from
    funext fun t ↦ B.zCoord_def i t]
  exact ContDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞)) (B.smooth i)

/-- Continuity of `SmoothBraid.zCoord`. -/
lemma continuous_zCoord (B : SmoothBraid n) (i : Fin n) : Continuous (B.zCoord i) :=
  (B.contDiff_zCoord i).continuous

/-- Initial height `z(0) = 1`. -/
lemma zCoord_zero (B : SmoothBraid n) (i : Fin n) : B.zCoord i 0 = 1 := by
  simp [zCoord_def, B.start_eq]

/-- Terminal height `z(1) = 0`. -/
lemma zCoord_one (B : SmoothBraid n) (i : Fin n) : B.zCoord i 1 = 0 := by
  simp [zCoord_def, B.end_eq]

/-- On `[0, 1]`, the `z`-coordinate of each strand is strictly decreasing. -/
theorem zCoord_strictAntiOn (B : SmoothBraid n) (i : Fin n) :
    StrictAntiOn (B.zCoord i) (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (B.continuous_zCoord i).continuousOn ?_
  intro x hx
  rw [show B.zCoord i = fun s ↦ B.strand i s 2 from funext fun s ↦ B.zCoord_def i s]
  exact B.z_deriv_neg i x (interior_subset hx)

/-- On `[0, 1]`, the `z`-coordinate of each strand takes values in `[0, 1]`. -/
theorem zCoord_mem_unitInterval (B : SmoothBraid n) (i : Fin n) {t : ℝ}
    (ht : t ∈ unitInterval) : B.zCoord i t ∈ unitInterval :=
  ⟨(B.zCoord_one i) ▸ (B.zCoord_strictAntiOn i).antitoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2,
   (B.zCoord_zero i) ▸ (B.zCoord_strictAntiOn i).antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1⟩

private noncomputable def heightEquiv (B : SmoothBraid n) (i : Fin n) :
    unitInterval ≃ unitInterval := by
  let f : unitInterval → unitInterval := fun t ↦
    ⟨1 - B.zCoord i t, Set.Icc.mem_iff_one_sub_mem.mp (B.zCoord_mem_unitInterval i t.2)⟩
  have hmono : StrictMono f := fun a b hab ↦
    Subtype.coe_lt_coe.mp (sub_lt_sub_left (B.zCoord_strictAntiOn i a.2 b.2 hab) 1)
  have hsurj : Function.Surjective f := fun u ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 - B.zCoord i t) (Set.Icc 0 1) :=
      (continuous_const.sub (B.continuous_zCoord i)).continuousOn
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont
      (by rw [B.zCoord_zero, B.zCoord_one, sub_self, sub_zero]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext hft⟩
  exact Equiv.ofBijective f ⟨hmono.injective, hsurj⟩

/-- Homeomorphism of `unitInterval` parametrizing the `i`-th strand by downward plane height
`u = 1 - z`: at `u : unitInterval`, the strand crosses `z = 1 - u` at `B.zHomeomorph i u`. -/
noncomputable def zHomeomorph (B : SmoothBraid n) (i : Fin n) : unitInterval ≃ₜ unitInterval :=
  ((Continuous.homeoOfEquivCompactToT2 (f := heightEquiv B i) <|
    Continuous.subtype_mk (continuous_const.sub ((B.continuous_zCoord i).comp
      continuous_subtype_val)) _).symm)

@[simp] theorem zCoord_zHomeomorph (B : SmoothBraid n) (i : Fin n) (u : unitInterval) :
    B.zCoord i (B.zHomeomorph i u : ℝ) = 1 - (u : ℝ) := by
  have h : heightEquiv B i (B.zHomeomorph i u) = u :=
    (Continuous.homeoOfEquivCompactToT2 (f := heightEquiv B i) _).apply_symm_apply u
  have hv := congrArg Subtype.val h
  change 1 - B.zCoord i (B.zHomeomorph i u : ℝ) = (u : ℝ) at hv
  linarith

@[simp] theorem zHomeomorph_zero (B : SmoothBraid n) (i : Fin n) : B.zHomeomorph i 0 = 0 :=
  Subtype.ext ((B.zCoord_strictAntiOn i).injOn (B.zHomeomorph i 0).2 unitInterval.zero_mem
    (by simp [B.zCoord_zero]))

@[simp] theorem zHomeomorph_one (B : SmoothBraid n) (i : Fin n) : B.zHomeomorph i 1 = 1 :=
  Subtype.ext ((B.zCoord_strictAntiOn i).injOn (B.zHomeomorph i 1).2 unitInterval.one_mem
    (by simp [B.zCoord_one]))

/-- The `z`-coordinate of strand `i` has nonvanishing negative derivative everywhere on `[0, 1]`,
witnessing the smooth inverse derivative formula for `zHomeomorph` on `(0, 1)`. -/
theorem hasDerivAt_zCoord_neg (B : SmoothBraid n) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (B.zCoord i) (deriv (B.zCoord i) t) t ∧ deriv (B.zCoord i) t < 0 := by
  refine ⟨((B.contDiff_zCoord i).differentiable (by simp) t).hasDerivAt, ?_⟩
  rw [show B.zCoord i = fun s ↦ B.strand i s 2 from funext fun s ↦ B.zCoord_def i s]
  exact B.z_deriv_neg i t ht

/-- Associated dynamical system (`main-en.tex` Section 1.3): intersecting the braid with the
moving horizontal plane `z = 1 - u` produces a continuous path in the ordered planar configuration
space `OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)`. -/
noncomputable def toConfigPath (B : SmoothBraid n) :
    Path (stdConfig n) (B.perm⁻¹ • stdConfig n) where
  toFun u :=
    { toFun := fun i ↦
        planePt (B.strand i (B.zHomeomorph i u : ℝ) 0) (B.strand i (B.zHomeomorph i u : ℝ) 1)
      injective' := fun i j hij ↦ by
        by_contra hne
        apply B.disjoint i j hne _ (B.zHomeomorph i u).2 _ (B.zHomeomorph j u).2
        ext k; fin_cases k
        · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
        · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
        · exact (B.zCoord_zHomeomorph i u).trans (B.zCoord_zHomeomorph j u).symm }
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro i
    exact continuous_planePt
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp <|
        (B.smooth i).continuous.comp <| continuous_subtype_val.comp (B.zHomeomorph i).continuous)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp <|
        (B.smooth i).continuous.comp <| continuous_subtype_val.comp (B.zHomeomorph i).continuous)
  source' := by
    ext i k; fin_cases k <;> simp [B.start_eq]
  target' := by
    ext i k; fin_cases k <;>
      simp [B.end_eq, OrderedConfigurationSpace.perm_smul_apply]

@[simp] lemma toConfigPath_apply (B : SmoothBraid n) (u : unitInterval) (i : Fin n) :
    B.toConfigPath u i =
      planePt (B.strand i (B.zHomeomorph i u : ℝ) 0)
        (B.strand i (B.zHomeomorph i u : ℝ) 1) := by
  unfold toConfigPath; rfl

/-- Projected loop in the unordered planar configuration space associated to a smooth braid. -/
noncomputable def toUnorderedConfigLoop (B : SmoothBraid n) :
    Path (stdUnorderedConfig n) (stdUnorderedConfig n) :=
  (B.toConfigPath.map UnorderedConfigurationSpace.continuous_mk).cast (stdUnorderedConfig_def n)
    ((stdUnorderedConfig_def n).trans
      (UnorderedConfigurationSpace.mk_smul B.perm⁻¹ (stdConfig n)).symm)

@[simp] lemma toUnorderedConfigLoop_apply (B : SmoothBraid n) (u : unitInterval) :
    B.toUnorderedConfigLoop u = UnorderedConfigurationSpace.mk (B.toConfigPath u) := by
  unfold toUnorderedConfigLoop
  rw [congrFun (Path.cast_coe _ _ _) u, congrFun (Path.map_coe _ _) u]
  rfl

end SmoothBraid

end SmoothBraids

/-! ### 4. Isotopy of Smooth Braids -/

/-- Isotopy between two smooth `n`-strand braids: a 1-parameter family of smooth braids
varying continuously in `(s, t) ∈ [0, 1] × ℝ`. -/
def SmoothBraidIsotopy {n : ℕ} (B₀ B₁ : SmoothBraid n) : Prop :=
  ∃ H : unitInterval → SmoothBraid n,
    H 0 = B₀ ∧ H 1 = B₁ ∧
      ∀ i, Continuous (fun p : unitInterval × ℝ ↦ (H p.1).strand i p.2)

/-- Characterization of `SmoothBraidIsotopy`. -/
lemma smoothBraidIsotopy_iff {n : ℕ} (B₀ B₁ : SmoothBraid n) :
    SmoothBraidIsotopy B₀ B₁ ↔
      ∃ H : unitInterval → SmoothBraid n,
        H 0 = B₀ ∧ H 1 = B₁ ∧
          ∀ i, Continuous (fun p : unitInterval × ℝ ↦ (H p.1).strand i p.2) := Iff.rfl

namespace SmoothBraidIsotopy

variable {n : ℕ}

/-- `SmoothBraidIsotopy` is reflexive. -/
theorem refl (B : SmoothBraid n) : SmoothBraidIsotopy B B :=
  ⟨fun _ ↦ B, rfl, rfl, fun i ↦ (B.smooth i).continuous.comp continuous_snd⟩

/-- `SmoothBraidIsotopy` is symmetric. -/
theorem symm {B₀ B₁ : SmoothBraid n} (h : SmoothBraidIsotopy B₀ B₁) : SmoothBraidIsotopy B₁ B₀ := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  exact ⟨fun s ↦ H (unitInterval.symm s), by simp [h1], by simp [h0], fun i ↦
    (hcont i).comp (unitInterval.continuous_symm.prodMap continuous_id)⟩

/-- `SmoothBraidIsotopy` is transitive. -/
theorem trans {B₀ B₁ B₂ : SmoothBraid n} (h₀₁ : SmoothBraidIsotopy B₀ B₁)
    (h₁₂ : SmoothBraidIsotopy B₁ B₂) : SmoothBraidIsotopy B₀ B₂ := by
  classical
  obtain ⟨H₁, h₁0, h₁1, hc₁⟩ := h₀₁
  obtain ⟨H₂, h₂0, h₂1, hc₂⟩ := h₁₂
  let H : unitInterval → SmoothBraid n := fun s ↦
    if (s : ℝ) ≤ 1 / 2 then H₁ (clampUnit (2 * (s : ℝ))) else H₂ (clampUnit (2 * (s : ℝ) - 1))
  refine ⟨H, ?_, ?_, fun i ↦ ?_⟩
  · have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simpa [H, hle, clampUnit_zero] using h₁0
  · have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    dsimp [H]; split_ifs with h
    · exact absurd h hnot
    · rw [h2, clampUnit_one, h₂1]
  · have hl : ContinuousOn (fun p : unitInterval × ℝ ↦ (H p.1).strand i p.2)
        {p | (p.1 : ℝ) ≤ 1 / 2} :=
      ((hc₁ i).comp ((continuous_clampUnit.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)).continuousOn.congr
        fun p (hp : (p.1 : ℝ) ≤ 1 / 2) ↦ by
          dsimp [H]; split_ifs with h
          · rfl
          · exact absurd hp h
    have hr0 : Continuous
        (fun p : unitInterval × ℝ ↦ (H₂ (clampUnit (2 * (p.1 : ℝ) - 1))).strand i p.2) :=
      (hc₂ i).comp (f := fun p : unitInterval × ℝ ↦ (clampUnit (2 * (p.1 : ℝ) - 1), p.2))
        (by fun_prop)
    have hr : ContinuousOn (fun p : unitInterval × ℝ ↦ (H p.1).strand i p.2)
        {p | (1 / 2 : ℝ) ≤ p.1} := by
      refine hr0.continuousOn.congr fun p (hp : (1 / 2 : ℝ) ≤ p.1) ↦ ?_
      rcases eq_or_lt_of_le hp with hhalf | hlt
      · have h2 : 2 * (p.1 : ℝ) = 1 := by linarith
        dsimp [H]; split_ifs with h
        · simp [h2, clampUnit_one, clampUnit_zero, h₁1, h₂0]
        · exact absurd hhalf.symm.le h
      · dsimp [H]; split_ifs with h
        · exact absurd h (not_le.mpr hlt)
        · rfl
    have hunion : {p : unitInterval × ℝ | (p.1 : ℝ) ≤ 1 / 2} ∪
        {p : unitInterval × ℝ | (1 / 2 : ℝ) ≤ p.1} = Set.univ := by ext x; simp [le_total]
    exact continuousOn_univ.mp (hunion ▸ hl.union_of_isClosed hr
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)))

/-- `SmoothBraidIsotopy` is an equivalence relation on `SmoothBraid n`. -/
theorem equivalence (n : ℕ) : Equivalence (@SmoothBraidIsotopy n) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma not_half_int (a k : ℕ) : (a : ℝ) + 3 / 2 ≠ (k : ℝ) + 1 := fun hk ↦ by
  have : 2 * a + 3 = 2 * k + 2 := by
    exact_mod_cast (by push_cast; linarith : ((2 * a + 3 : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ))
  omega

/-- Isotopic smooth braids induce the exact same strand permutation. -/
theorem perm_eq {B₀ B₁ : SmoothBraid n} (h : SmoothBraidIsotopy B₀ B₁) : B₀.perm = B₁.perm := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  ext i : 1; by_contra hne
  have hval_ne : (B₀.perm i : ℕ) ≠ (B₁.perm i : ℕ) := fun h' ↦ hne (Fin.ext h')
  let g : ℝ → ℝ := fun s ↦ (H (clampUnit s)).strand i 1 0
  have hg_cont : Continuous g := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
    ((hcont i).comp (continuous_clampUnit.prodMk continuous_const))
  have hg0 : g 0 = (B₀.perm i : ℝ) + 1 := by simp [g, clampUnit_zero, h0, B₀.end_eq]
  have hg1 : g 1 = (B₁.perm i : ℝ) + 1 := by simp [g, clampUnit_one, h1, B₁.end_eq]
  obtain ⟨x, s, hs, hgs, hxne⟩ :
      ∃ x : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1, g s = x ∧ (∀ k : ℕ, x ≠ (k : ℝ) + 1) := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have hltR : ((B₀.perm i : ℕ) : ℝ) + 1 ≤ ((B₁.perm i : ℕ) : ℝ) := by exact_mod_cast hlt
      have hmem : ((B₀.perm i : ℝ) + 3 / 2) ∈ Set.Icc (g 0) (g 1) := by
        rw [hg0, hg1]; constructor <;> linarith
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
      exact ⟨(B₀.perm i : ℝ) + 3 / 2, s, hs, hgs, not_half_int _⟩
    · have hltR : ((B₁.perm i : ℕ) : ℝ) + 1 ≤ ((B₀.perm i : ℕ) : ℝ) := by exact_mod_cast hlt
      have hmem : ((B₁.perm i : ℝ) + 3 / 2) ∈ Set.Icc (g 1) (g 0) := by
        rw [hg0, hg1]; constructor <;> linarith
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn hmem
      exact ⟨(B₁.perm i : ℝ) + 3 / 2, s, hs, hgs, not_half_int _⟩
  have hval : g s = ((H ⟨s, hs⟩).perm i : ℝ) + 1 := by
    simp [g, clampUnit_of_mem hs, (H ⟨s, hs⟩).end_eq]
  exact hxne ((H ⟨s, hs⟩).perm i) (hgs.symm.trans hval)

private noncomputable def heightFamilyEquiv {n : ℕ} (H : unitInterval → SmoothBraid n)
    (i : Fin n) : unitInterval × unitInterval ≃ unitInterval × unitInterval where
  toFun p := (p.1, ⟨1 - (H p.1).zCoord i p.2,
    Set.Icc.mem_iff_one_sub_mem.mp ((H p.1).zCoord_mem_unitInterval i p.2.2)⟩)
  invFun q := (q.1, (H q.1).zHomeomorph i q.2)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have hz : (H p.1).zCoord i ((H p.1).zHomeomorph i ⟨1 - (H p.1).zCoord i p.2,
        Set.Icc.mem_iff_one_sub_mem.mp ((H p.1).zCoord_mem_unitInterval i p.2.2)⟩ : ℝ) =
        (H p.1).zCoord i p.2 := by rw [(H p.1).zCoord_zHomeomorph]; simp
    exact ((H p.1).zCoord_strictAntiOn i).injOn ((H p.1).zHomeomorph i _).2 p.2.2 hz
  right_inv q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have hv := (H q.1).zCoord_zHomeomorph i q.2
    change 1 - (H q.1).zCoord i ((H q.1).zHomeomorph i q.2 : ℝ) = (q.2 : ℝ)
    linarith

private lemma continuous_zHomeomorph_family {n : ℕ} (H : unitInterval → SmoothBraid n)
    (hcont : ∀ i, Continuous (fun p : unitInterval × ℝ ↦ (H p.1).strand i p.2))
    (i : Fin n) :
    Continuous (fun q : unitInterval × unitInterval ↦ (H q.1).zHomeomorph i q.2) := by
  let h : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
    Continuous.homeoOfEquivCompactToT2 (f := heightFamilyEquiv H i) <|
      continuous_fst.prodMk (Continuous.subtype_mk (continuous_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((hcont i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))) _)
  exact continuous_snd.comp h.continuous_symm

/-- Isotopy of smooth braids induces a path homotopy between their dynamical systems in ordered
planar configuration space. -/
theorem toConfigPath_homotopic {B₀ B₁ : SmoothBraid n} (h : SmoothBraidIsotopy B₀ B₁) :
    (B₀.toConfigPath).Homotopic ((B₁.toConfigPath).cast rfl (by rw [h.perm_eq])) := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  have hzcont := continuous_zHomeomorph_family H hcont
  refine ⟨{
    toFun := fun p ↦ (H p.1).toConfigPath p.2
    continuous_toFun := by
      rw [OrderedConfigurationSpace.continuous_iff]; intro i
      exact continuous_planePt
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          ((hcont i).comp (continuous_fst.prodMk (continuous_subtype_val.comp (hzcont i)))))
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          ((hcont i).comp (continuous_fst.prodMk (continuous_subtype_val.comp (hzcont i)))))
    map_zero_left := fun t ↦ OrderedConfigurationSpace.ext fun i ↦
      congrArg (fun B : SmoothBraid n ↦ B.toConfigPath t i) h0
    map_one_left := fun t ↦ OrderedConfigurationSpace.ext fun i ↦
      congrArg (fun B : SmoothBraid n ↦ B.toConfigPath t i) h1
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht
      · simp
      · rw [Set.mem_singleton_iff] at ht; subst ht; ext i k
        have heq : (H s).perm = B₀.perm := (perm_eq
          ⟨fun r ↦ H ⟨(r : ℝ) * (s : ℝ), unitInterval.mul_mem r.2 s.2⟩,
            by convert h0 using 2; ext; simp,
            congrArg H (Subtype.ext (one_mul (s : ℝ))),
            fun j ↦ (hcont j).comp ((Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
              (fun p ↦ unitInterval.mul_mem p.1.2 s.2)).prodMk continuous_snd)⟩).symm
        simp [heq, OrderedConfigurationSpace.perm_smul_apply] }⟩

/-- Isotopy of smooth braids induces a path homotopy between their projected loops in
unordered planar configuration space. -/
theorem toUnorderedConfigLoop_homotopic {B₀ B₁ : SmoothBraid n} (h : SmoothBraidIsotopy B₀ B₁) :
    (B₀.toUnorderedConfigLoop).Homotopic (B₁.toUnorderedConfigLoop) :=
  (toConfigPath_homotopic h).map
    ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩

end SmoothBraidIsotopy

/-! ### 5. Equivariant Path-Quotient Transport Helpers -/

section PathQuotHelpers

/-- Action of `σ : Equiv.Perm I` on path-homotopy classes in `OrderedConfigurationSpace X I`. -/
noncomputable def quotSmul {X : Type*} [TopologicalSpace X] {I : Type*}
    (σ : Equiv.Perm I) {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    Path.Homotopic.Quotient (σ • p) (σ • q) :=
  γ.map ⟨fun p ↦ σ • p, continuous_const_smul σ⟩

lemma quotSmul_def {X : Type*} [TopologicalSpace X] {I : Type*} (σ : Equiv.Perm I)
    {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    quotSmul σ γ = γ.map ⟨fun p ↦ σ • p, continuous_const_smul σ⟩ := by unfold quotSmul; rfl

lemma quotSmul_refl {X : Type*} [TopologicalSpace X] {I : Type*} (σ : Equiv.Perm I)
    (p : OrderedConfigurationSpace X I) :
    quotSmul σ (Path.Homotopic.Quotient.refl p) = Path.Homotopic.Quotient.refl (σ • p) := by
  rw [quotSmul_def, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map]; rfl

lemma quotSmul_trans {X : Type*} [TopologicalSpace X] {I : Type*} (σ : Equiv.Perm I)
    {p q r : OrderedConfigurationSpace X I} (γ₁ : Path.Homotopic.Quotient p q)
    (γ₂ : Path.Homotopic.Quotient q r) :
    quotSmul σ (γ₁.trans γ₂) = (quotSmul σ γ₁).trans (quotSmul σ γ₂) := by
  induction γ₁, γ₂ using Path.Homotopic.Quotient.ind₂ with
  | mk _ _ => simp only [quotSmul_def, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans]

lemma quotSmul_symm {X : Type*} [TopologicalSpace X] {I : Type*} (σ : Equiv.Perm I)
    {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    quotSmul σ γ.symm = (quotSmul σ γ).symm := by
  induction γ using Path.Homotopic.Quotient.ind with | _ _ => rfl

lemma quotSmul_mul {X : Type*} [TopologicalSpace X] {I : Type*} (σ τ : Equiv.Perm I)
    {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    (quotSmul σ (quotSmul τ γ)).cast (mul_smul σ τ p) (mul_smul σ τ q) =
      quotSmul (σ * τ) γ := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ a =>
    simp only [quotSmul_def, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk
      (by ext t i; simp [OrderedConfigurationSpace.perm_smul_apply, mul_inv_rev])

lemma quotSmul_quotSmul {X : Type*} [TopologicalSpace X] {I : Type*} (σ τ : Equiv.Perm I)
    {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    quotSmul σ (quotSmul τ γ) =
      (quotSmul (σ * τ) γ).cast (mul_smul σ τ p).symm (mul_smul σ τ q).symm := by
  rw [← quotSmul_mul σ τ γ, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl]

lemma quotSmul_one {X : Type*} [TopologicalSpace X] {I : Type*}
    {p q : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient p q) :
    (quotSmul (1 : Equiv.Perm I) γ).cast (one_smul (Equiv.Perm I) p).symm
        (one_smul (Equiv.Perm I) q).symm = γ := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ a =>
    simp only [quotSmul_def, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (by ext t i; simp)

lemma quotSmul_cast {X : Type*} [TopologicalSpace X] {I : Type*} (σ : Equiv.Perm I)
    {a b a' b' : OrderedConfigurationSpace X I} (ha : a' = a) (hb : b' = b)
    (γ : Path.Homotopic.Quotient a b) : quotSmul σ (γ.cast ha hb) =
      (quotSmul σ γ).cast (congrArg (σ • ·) ha) (congrArg (σ • ·) hb) := by subst ha hb; simp

lemma quot_cast_inj {X : Type*} [TopologicalSpace X] {a b a' b' : X} {ha : a' = a} {hb : b' = b}
    {p q : Path.Homotopic.Quotient a b} (h : p.cast ha hb = q.cast ha hb) : p = q := by
  subst ha hb; simpa using h

lemma quot_cast_eq_iff {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    {ha : a' = a} {hb : b' = b} {p : Path.Homotopic.Quotient a b}
    {q : Path.Homotopic.Quotient a' b'} :
    p.cast ha hb = q ↔ p = q.cast ha.symm hb.symm := by subst ha hb; simp

private lemma quot_cast_self {X : Type*} [TopologicalSpace X] {a b : X} {ha : a = a} {hb : b = b}
    (γ : Path.Homotopic.Quotient a b) : γ.cast ha hb = γ :=
  Path.Homotopic.Quotient.cast_rfl_rfl γ

lemma trans_cast_left {X : Type*} [TopologicalSpace X] {a b c a' : X}
    (γ₁ : Path.Homotopic.Quotient a b) (γ₂ : Path.Homotopic.Quotient b c)
    (ha : a' = a) {hb : b = b} :
    (γ₁.cast ha hb).trans γ₂ = (γ₁.trans γ₂).cast ha rfl := by subst ha; simp

lemma trans_cast_right {X : Type*} [TopologicalSpace X] {a b c c' : X}
    (γ₁ : Path.Homotopic.Quotient a b) (γ₂ : Path.Homotopic.Quotient b c)
    {hb : b = b} (hc : c' = c) :
    γ₁.trans (γ₂.cast hb hc) = (γ₁.trans γ₂).cast rfl hc := by subst hc; simp

lemma trans_cast_mid {X : Type*} [TopologicalSpace X] {a b b' c : X}
    (γ₁ : Path.Homotopic.Quotient a b) (γ₂ : Path.Homotopic.Quotient b' c) (hb : b = b') :
    (γ₁.cast rfl hb.symm).trans γ₂ = γ₁.trans (γ₂.cast hb rfl) := by subst hb; simp

lemma trans_cast_cast {X : Type*} [TopologicalSpace X] {a a' b b' c c' : X}
    (ha : a' = a) (hb₁ hb₂ : b' = b) (hc : c' = c)
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.cast ha hb₁).trans (q.cast hb₂ hc) = (p.trans q).cast ha hc := by subst ha hb₁ hc; simp

lemma quot_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using Path.Homotopic.Quotient.ind₂ with
  | mk _ _ => simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans]

lemma map_quotSmul {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(OrderedConfigurationSpace X I, OrderedConfigurationSpace Y J))
    (τ : Equiv.Perm I) (τ' : Equiv.Perm J) (hτ : ∀ q, f (τ • q) = τ' • f q)
    {a b : OrderedConfigurationSpace X I} (γ : Path.Homotopic.Quotient a b) :
    (quotSmul τ γ).map f = (quotSmul τ' (γ.map f)).cast (hτ a) (hτ b) := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    simp only [quotSmul_def, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk
      (by ext u k; exact congrArg (fun q ↦ q k) (hτ (p u)))

lemma mapOfEmbedding_smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {e : X → Y} (he : IsEmbedding e) (σ : Equiv.Perm (Fin n))
    (p : OrderedConfigurationSpace X (Fin n)) :
    OrderedConfigurationSpace.mapOfEmbedding he (σ • p) =
      σ • OrderedConfigurationSpace.mapOfEmbedding he p := by
  ext k; simp [OrderedConfigurationSpace.perm_smul_apply]

end PathQuotHelpers

end Papers.arxiv_2606_20473
