
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Exposed

/-!
# Sharpness Constructions for Andrews' Theorem and the Lattice-Point Volume Bound

Formalization of the tightness constructions in Appendix A.2 (`\label{thm:volume-vertex-tight}`)
and Appendix A.4 (`\label{sec:volume-lattice_point}`) of Travis Dillon's note
*Small lattice polytopes have few vertices* (`arXiv:2606.30856`):

- **Paraboloid lattice polytope** (`Papers.«arxiv-2606.30856».paraboloidPolytope`): for `d, n : ℕ`,
  the convex hull in `EuclideanSpace ℝ (Fin (d + 1))` of the `(2n + 1)^d` integer lattice points
  `(x, ‖x‖²)` with `x ∈ {-n, ..., n}^d`. Strict convexity of `x ↦ ‖x‖²` exposes every point of
  the grid, so `vertexCount (paraboloidPolytope d n) = (2 * n + 1) ^ d`.
- **Two-sided volume bounds and tightness** (`volume_paraboloidPolytope_ge`,
  `volume_paraboloidPolytope_le`, `andrews_theorem_tight`): inscribing the pyramid with apex `0`
  and base `{±n}^d × {d n²}` gives `Vol(P) ≥ (d / (d + 1)) 2^d n^(d + 2)`, while enclosing `P`
  in `[-n, n]^d × [0, d n²]` gives `Vol(P) ≤ d 2^d n^(d + 2)`, establishing
  `Vol(P)^((D - 1) / (D + 1)) ≤ C_D * vertexCount P` in dimension `D = d + 1`.
- **Integer grid cube** (`Papers.«arxiv-2606.30856».gridCubePointSet`,
  `Papers.«arxiv-2606.30856».volume_convexHull_gridCubePointSet`): the `n^d` lattice points
  `{1, ..., n}^d` in `ℝ^d` have convex hull `[1, n]^d` of volume `(n - 1)^d ≤ (n + 1)^d`.

## Main declarations

- `Papers.«arxiv-2606.30856».paraboloidPoint`,
  `Papers.«arxiv-2606.30856».paraboloidPointSet`,
  `Papers.«arxiv-2606.30856».paraboloidPolytope`
- `Papers.«arxiv-2606.30856».isLatticePolytope_paraboloidPolytope`,
  `Papers.«arxiv-2606.30856».extremePoints_paraboloidPolytope`,
  `Papers.«arxiv-2606.30856».vertexCount_paraboloidPolytope`
- `Papers.«arxiv-2606.30856».volume_paraboloidPolytope_ge`,
  `Papers.«arxiv-2606.30856».volume_paraboloidPolytope_le`,
  `Papers.«arxiv-2606.30856».andrews_theorem_tight`
- `Papers.«arxiv-2606.30856».gridCubePointSet`,
  `Papers.«arxiv-2606.30856».volume_convexHull_gridCubePointSet`

## Source correspondence

- `main.tex`:
  - Appendix A.2 (`\label{thm:volume-vertex-tight}`, lines 221–238):
    `paraboloidPointSet`, `paraboloidPolytope`, `vertexCount_paraboloidPolytope`,
    `volume_paraboloidPolytope_ge`, `volume_paraboloidPolytope_le`, `andrews_theorem_tight`.
  - Appendix A.4 (line 283): `gridCubePointSet`, `volume_convexHull_gridCubePointSet`.
-/

@[expose] public section

open Convex Finset MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2606_30856

/-! ### 1. Paraboloid lattice polytope and vertex count -/

section ParaboloidPolytope

/-- Integer lattice coordinates `(x, ∑ i, (x i)²)` in `Fin (d + 1) → ℤ`. -/
def paraboloidCoord {d : ℕ} (x : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.snoc x (∑ i : Fin d, x i ^ 2)

/-- Lift `(x, ‖x‖²)` into `EuclideanSpace ℝ (Fin (d + 1))`. -/
def paraboloidPoint {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  zLatticeVec (paraboloidCoord x)

@[simp]
theorem paraboloidPoint_castSucc {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    paraboloidPoint x i.castSucc = (x i : ℝ) := by
  simp [paraboloidPoint, paraboloidCoord]

@[simp]
theorem paraboloidPoint_last {d : ℕ} (x : Fin d → ℤ) :
    paraboloidPoint x (Fin.last d) = ∑ i : Fin d, (x i : ℝ) ^ 2 := by
  simp [paraboloidPoint, paraboloidCoord]

theorem paraboloidPoint_injective (d : ℕ) : Function.Injective (@paraboloidPoint d) := by
  intro x y h
  ext i
  have hi := congrArg (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ p i.castSucc) h
  simpa using hi

/-- The integer grid `{-n, ..., n}^d`. -/
def paraboloidGrid (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem card_paraboloidGrid (d n : ℕ) : (paraboloidGrid d n).card = (2 * n + 1) ^ d := by
  rw [paraboloidGrid, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The finite set `X = {(x, ‖x‖²) : x ∈ {-n, ..., n}^d}` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def paraboloidPointSet (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin (d + 1))) :=
  (paraboloidGrid d n).image paraboloidPoint

theorem card_paraboloidPointSet (d n : ℕ) :
    (paraboloidPointSet d n).card = (2 * n + 1) ^ d := by
  rw [paraboloidPointSet, Finset.card_image_of_injective _ (paraboloidPoint_injective d),
    card_paraboloidGrid]

/-- The paraboloid lattice polytope `P = conv(X)` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def paraboloidPolytope (d n : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  convexHull ℝ (paraboloidPointSet d n : Set (EuclideanSpace ℝ (Fin (d + 1))))

/-- `paraboloidPolytope d n` is a lattice polytope in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isLatticePolytope_paraboloidPolytope (d n : ℕ) :
    IsLatticePolytope (paraboloidPolytope d n) := by
  refine isLatticePolytope_iff_exists_finset.mpr ⟨(paraboloidGrid d n).image paraboloidCoord, ?_⟩
  rw [paraboloidPolytope, paraboloidPointSet, Finset.coe_image, Finset.coe_image,
    Set.image_image]
  rfl

private noncomputable def paraboloidExposeDual {d : ℕ} (x : Fin d → ℤ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ 2 * (x i : ℝ)) (-1 : ℝ)))

private theorem paraboloidExposeDual_apply {d : ℕ} (x : Fin d → ℤ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    paraboloidExposeDual x p =
      (∑ i : Fin d, 2 * (x i : ℝ) * p i.castSucc) - p (Fin.last d) := by
  rw [paraboloidExposeDual, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last,
    mul_comm, sub_eq_neg_add]
  ring

/-- Every point of `paraboloidPointSet d n` is an extreme point of `paraboloidPolytope d n`,
so `vertexCount (paraboloidPolytope d n) = (2 * n + 1) ^ d`. -/
theorem extremePoints_paraboloidPolytope (d n : ℕ) :
    (paraboloidPolytope d n).extremePoints ℝ =
      (paraboloidPointSet d n : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine Subset.antisymm extremePoints_convexHull_subset fun p hp ↦ ?_
  rw [Finset.mem_coe, paraboloidPointSet, Finset.mem_image] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  refine exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr ?_)
  refine fun _ ↦ ⟨paraboloidExposeDual x, ?_⟩
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun hq ↦ ?_, fun ⟨hqP, hqmax⟩ ↦ ?_⟩
  · subst hq
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)), ?_⟩
    intro y hyP
    have hle : ∀ z ∈ (paraboloidPointSet d n : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        paraboloidExposeDual x z ≤ paraboloidExposeDual x (paraboloidPoint x) := by
      intro z hz
      rw [Finset.mem_coe, paraboloidPointSet, Finset.mem_image] at hz
      obtain ⟨w, _, rfl⟩ := hz
      rw [paraboloidExposeDual_apply, paraboloidExposeDual_apply]
      simp only [paraboloidPoint_castSucc, paraboloidPoint_last]
      have hsq : 0 ≤ ∑ i : Fin d, ((w i : ℝ) - (x i : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hid : (∑ i : Fin d, 2 * (x i : ℝ) * (w i : ℝ)) - ∑ i : Fin d, (w i : ℝ) ^ 2 =
          ((∑ i : Fin d, 2 * (x i : ℝ) * (x i : ℝ)) - ∑ i : Fin d, (x i : ℝ) ^ 2) -
            ∑ i : Fin d, ((w i : ℝ) - (x i : ℝ)) ^ 2 := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    have hsub : paraboloidPolytope d n ⊆
        {z | paraboloidExposeDual x z ≤ paraboloidExposeDual x (paraboloidPoint x)} :=
      convexHull_min hle ((convex_Iic _).linear_preimage (paraboloidExposeDual x).toLinearMap)
    exact hsub hyP
  · have hmax := hqmax (paraboloidPoint x)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
    have hstrict : ∀ z ∈ (paraboloidPointSet d n : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        z ≠ paraboloidPoint x →
        paraboloidExposeDual x z < paraboloidExposeDual x (paraboloidPoint x) := by
      intro z hz hne
      rw [Finset.mem_coe, paraboloidPointSet, Finset.mem_image] at hz
      obtain ⟨w, _, rfl⟩ := hz
      have hwx : w ≠ x := fun h ↦ hne (congrArg paraboloidPoint h)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ ≠ x i₀ := by
        by_contra hall; push Not at hall; exact hwx (funext hall)
      have hdiff_ne : (w i₀ : ℝ) - (x i₀ : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hi₀)
      have hpos : 0 < ∑ i : Fin d, ((w i : ℝ) - (x i : ℝ)) ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hdiff_ne⟩
      rw [paraboloidExposeDual_apply, paraboloidExposeDual_apply]
      simp only [paraboloidPoint_castSucc, paraboloidPoint_last]
      have hid : (∑ i : Fin d, 2 * (x i : ℝ) * (w i : ℝ)) - ∑ i : Fin d, (w i : ℝ) ^ 2 =
          ((∑ i : Fin d, 2 * (x i : ℝ) * (x i : ℝ)) - ∑ i : Fin d, (x i : ℝ) ^ 2) -
            ∑ i : Fin d, ((w i : ℝ) - (x i : ℝ)) ^ 2 := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    by_contra hq_ne
    have hlt : paraboloidExposeDual x q < paraboloidExposeDual x (paraboloidPoint x) := by
      rw [paraboloidPolytope] at hqP
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hqP
      have hex_ne : ∃ z ∈ paraboloidPointSet d n, 0 < w z ∧ z ≠ paraboloidPoint x := by
        by_contra hnone; push Not at hnone
        have heq_sum : ∑ z ∈ paraboloidPointSet d n, w z • z = paraboloidPoint x := by
          have hall0 : ∀ z ∈ paraboloidPointSet d n, z ≠ paraboloidPoint x → w z = 0 :=
            fun z hz hne ↦ le_antisymm
              (not_lt.mp fun hpos ↦ hne (hnone z hz hpos)) (hw_nn z hz)
          have hmemx : paraboloidPoint x ∈ paraboloidPointSet d n :=
            Finset.mem_image_of_mem _ hx
          have hw_x : w (paraboloidPoint x) = 1 := by
            rw [← hw_sum, ← Finset.add_sum_erase _ _ hmemx]
            have hrest : ∑ z ∈ (paraboloidPointSet d n).erase (paraboloidPoint x), w z = 0 :=
              Finset.sum_eq_zero fun z hz ↦
                hall0 z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
            linarith
          have hrest : ∑ z ∈ (paraboloidPointSet d n).erase (paraboloidPoint x), w z • z = 0 :=
            Finset.sum_eq_zero fun z hz ↦ by
              rw [hall0 z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz), zero_smul]
          rw [← Finset.add_sum_erase _ _ hmemx, hw_x, one_smul, hrest, add_zero]
        exact hq_ne heq_sum
      obtain ⟨z₀, hz₀, hwz₀, hz₀_ne⟩ := hex_ne
      calc paraboloidExposeDual x (∑ z ∈ paraboloidPointSet d n, w z • z)
          = ∑ z ∈ paraboloidPointSet d n, w z * paraboloidExposeDual x z := by
            simp [map_sum, map_smul, smul_eq_mul]
        _ < ∑ z ∈ paraboloidPointSet d n,
              w z * paraboloidExposeDual x (paraboloidPoint x) := by
            refine Finset.sum_lt_sum (fun z hz ↦ ?_) ⟨z₀, hz₀, ?_⟩
            · by_cases hzx : z = paraboloidPoint x
              · subst hzx; exact le_rfl
              · exact mul_le_mul_of_nonneg_left (hstrict z hz hzx).le (hw_nn z hz)
            · exact mul_lt_mul_of_pos_left (hstrict z₀ hz₀ hz₀_ne) hwz₀
        _ = paraboloidExposeDual x (paraboloidPoint x) := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith

/-- Exact vertex count `|vert(P)| = (2n + 1)^d` of the paraboloid lattice polytope. -/
theorem vertexCount_paraboloidPolytope (d n : ℕ) :
    vertexCount (paraboloidPolytope d n) = (2 * n + 1) ^ d := by
  rw [vertexCount_def, extremePoints_paraboloidPolytope, Set.ncard_coe_finset,
    card_paraboloidPointSet]

end ParaboloidPolytope

/-! ### 2. Upper and lower volume bounds and tightness -/

section ParaboloidVolume

private lemma volume_euclid_box_ne_top {m : ℕ} (a b : Fin m → ℝ) :
    volume {p : EuclideanSpace ℝ (Fin m) | ∀ i, p i ∈ Set.Icc (a i) (b i)} ≠ ⊤ := by
  have hmeas : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hpre : {p : EuclideanSpace ℝ (Fin m) | ∀ i, p i ∈ Set.Icc (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' (Set.Icc a b) := by
    ext p
    simp [Pi.le_def, forall_and]
  rw [hpre, hmeas.measure_preimage_equiv, Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

private lemma volume_real_euclid_box {m : ℕ} (a b : Fin m → ℝ) (hab : a ≤ b) :
    volume.real {p : EuclideanSpace ℝ (Fin m) | ∀ i, p i ∈ Set.Icc (a i) (b i)} =
      ∏ i : Fin m, (b i - a i) := by
  have hmeas : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hpre : {p : EuclideanSpace ℝ (Fin m) | ∀ i, p i ∈ Set.Icc (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' (Set.Icc a b) := by
    ext p
    simp [Pi.le_def, forall_and]
  rw [hpre, Measure.real, hmeas.measure_preimage_equiv, Real.volume_Icc_pi_toReal hab]

/-- Upper volume bound: `paraboloidPolytope d n ⊆ [-n, n]^d × [0, d n²]`, so
`Vol(P) ≤ d · 2^d · n^(d + 2)`. -/
theorem volume_paraboloidPolytope_le (d n : ℕ) :
    volume.real (paraboloidPolytope d n) ≤ (d : ℝ) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := by
  let a : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ -(n : ℝ)) (0 : ℝ)
  let b : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ (n : ℝ)) ((d : ℝ) * (n : ℝ) ^ 2)
  let boxSet : Set (EuclideanSpace ℝ (Fin (d + 1))) := {p | ∀ i, p i ∈ Set.Icc (a i) (b i)}
  have hab : a ≤ b := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [a, b, Fin.snoc_last]; positivity
    · simp only [a, b, Fin.snoc_castSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbox_conv : Convex ℝ boxSet := by
    intro p hp q hq u v hu hv huv i
    have hp1 : a i ≤ p.ofLp i := (hp i).1
    have hp2 : p.ofLp i ≤ b i := (hp i).2
    have hq1 : a i ≤ q.ofLp i := (hq i).1
    have hq2 : q.ofLp i ≤ b i := (hq i).2
    change u * p.ofLp i + v * q.ofLp i ∈ Set.Icc (a i) (b i)
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · calc a i = (u + v) * a i := by rw [huv, one_mul]
        _ = u * a i + v * a i := by ring
        _ ≤ u * p.ofLp i + v * q.ofLp i := by gcongr
    · calc u * p.ofLp i + v * q.ofLp i ≤ u * b i + v * b i := by gcongr
        _ = (u + v) * b i := by ring
        _ = b i := by rw [huv, one_mul]
  have hsub : paraboloidPolytope d n ⊆ boxSet := by
    refine convexHull_min ?_ hbox_conv
    intro p hp i
    rw [Finset.mem_coe, paraboloidPointSet, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [paraboloidGrid, Fintype.mem_piFinset] at hx
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [a, b, Fin.snoc_last, paraboloidPoint_last, Set.mem_Icc]
      refine ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
      calc ∑ j : Fin d, (x j : ℝ) ^ 2
          ≤ ∑ _j : Fin d, (n : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := Finset.mem_Icc.mp (hx j)
            have hjR : -(n : ℝ) ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ (n : ℝ) :=
              ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
            nlinarith
        _ = (d : ℝ) * (n : ℝ) ^ 2 := by simp
    · simp only [a, b, Fin.snoc_castSucc, paraboloidPoint_castSucc, Set.mem_Icc]
      have hj := Finset.mem_Icc.mp (hx j)
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  calc volume.real (paraboloidPolytope d n)
      ≤ volume.real boxSet := measureReal_mono hsub (volume_euclid_box_ne_top a b)
    _ = ∏ i : Fin (d + 1), (b i - a i) := volume_real_euclid_box a b hab
    _ = (d : ℝ) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := by
        rw [Fin.prod_univ_castSucc]
        simp only [a, b, Fin.snoc_castSucc, Fin.snoc_last, sub_zero, sub_neg_eq_add,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Inscribed pyramid lower bound (Appendix A.2): `paraboloidPolytope d n` contains the pyramid
with apex `0` and base `{±n}^d × {d n²}`, so `Vol(P) ≥ (d / (d + 1)) 2^d n^(d + 2)`. -/
theorem volume_paraboloidPolytope_ge (d n : ℕ) :
    ((d : ℝ) / ((d : ℝ) + 1)) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 ≤
      volume.real (paraboloidPolytope d n) := by
  by_cases hdn : d = 0 ∨ n = 0
  · rcases hdn with rfl | rfl <;> simp [measureReal_nonneg]
  push Not at hdn
  obtain ⟨hd0, hn0⟩ := hdn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let H : ℝ := (d : ℝ) * (n : ℝ) ^ 2
  have hH_pos : 0 < H := by positivity
  let pyr : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {p | p (Fin.last d) ∈ Set.Icc 0 H ∧
      ∀ j : Fin d, |p j.castSucc| ≤ p (Fin.last d) / ((d : ℝ) * (n : ℝ))}
  have hpyr_sub : pyr ⊆ paraboloidPolytope d n := by
    intro p ⟨hz, hcoord⟩
    set z : ℝ := p (Fin.last d)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ paraboloidPolytope d n := by
      have h0_grid : (0 : Fin d → ℤ) ∈ paraboloidGrid d n := by
        rw [paraboloidGrid, Fintype.mem_piFinset]; intro _; simp
      have h0_pt : paraboloidPoint (0 : Fin d → ℤ) = 0 := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ by simp) i; simp
      rw [← h0_pt]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h0_grid))
    have hbase_mem : ∀ y : Fin d → ℝ, (∀ j, y j ∈ Set.Icc (-(n : ℝ)) (n : ℝ)) →
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y H) ∈ paraboloidPolytope d n := by
      intro y hy
      have hind : ∀ m : ℕ, ∀ y : Fin d → ℝ, (∀ j, y j ∈ Set.Icc (-(n : ℝ)) (n : ℝ)) →
          (Finset.univ.filter fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)).card ≤ m →
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y H) ∈ paraboloidPolytope d n := by
        intro m
        induction m with
        | zero =>
          intro y hy hcard
          have hsign : ∀ j : Fin d, y j = (n : ℝ) ∨ y j = -(n : ℝ) := by
            intro j
            by_contra hnot
            push Not at hnot
            have hj : j ∈ Finset.univ.filter
                (fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
            have hpos := Finset.card_pos.mpr ⟨j, hj⟩
            omega
          let s : Fin d → ℤ := fun j ↦ if y j = (n : ℝ) then (n : ℤ) else -(n : ℤ)
          have hs_grid : s ∈ paraboloidGrid d n := by
            rw [paraboloidGrid, Fintype.mem_piFinset]
            intro j; dsimp only [s]; split_ifs <;> simp
          have hs_eq : paraboloidPoint s = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y H) := by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [paraboloidPoint_last, Fin.snoc_last, H]
              have hsq (j : Fin d) : (s j : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
                dsimp only [s]; split_ifs <;> simp
              simp [hsq]
            · simp only [paraboloidPoint_castSucc, Fin.snoc_castSucc, s]
              split_ifs with hpos
              · simp [hpos]
              · have hneg := (hsign j).resolve_left hpos
                simp [hneg]
          rw [← hs_eq]
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs_grid))
        | succ m ihm =>
          intro y hy hcard
          by_cases h0 : (Finset.univ.filter fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)).card ≤ m
          · exact ihm y hy h0
          · have hpos :
                0 < (Finset.univ.filter fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)).card :=
              by omega
            obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
            have hj₀_ne := (Finset.mem_filter.mp hj₀).2
            let yPos : Fin d → ℝ := Function.update y j₀ (n : ℝ)
            let yNeg : Fin d → ℝ := Function.update y j₀ (-(n : ℝ))
            have hyPos : ∀ j, yPos j ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := fun j ↦ by
              dsimp only [yPos]; by_cases h : j = j₀ <;> simp [h, hy j, Nat.cast_nonneg]
            have hyNeg : ∀ j, yNeg j ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := fun j ↦ by
              dsimp only [yNeg]; by_cases h : j = j₀ <;> simp [h, hy j, Nat.cast_nonneg]
            have hsubPos :
                (Finset.univ.filter fun j : Fin d ↦ yPos j ≠ (n : ℝ) ∧ yPos j ≠ -(n : ℝ)) ⊆
                (Finset.univ.filter fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)).erase j₀ := by
              intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              have hj_ne : j ≠ j₀ := fun h ↦ by subst h; simp [yPos] at hj'
              rw [Finset.mem_erase]
              refine ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
              simpa [yPos, hj_ne] using hj'
            have hsubNeg :
                (Finset.univ.filter fun j : Fin d ↦ yNeg j ≠ (n : ℝ) ∧ yNeg j ≠ -(n : ℝ)) ⊆
                (Finset.univ.filter fun j : Fin d ↦ y j ≠ (n : ℝ) ∧ y j ≠ -(n : ℝ)).erase j₀ := by
              intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              have hj_ne : j ≠ j₀ := fun h ↦ by subst h; simp [yNeg] at hj'
              rw [Finset.mem_erase]
              refine ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
              simpa [yNeg, hj_ne] using hj'
            have hcardPos : (Finset.univ.filter fun j : Fin d ↦
                yPos j ≠ (n : ℝ) ∧ yPos j ≠ -(n : ℝ)).card ≤ m := by
              have := Finset.card_le_card hsubPos
              rw [Finset.card_erase_of_mem hj₀] at this; omega
            have hcardNeg : (Finset.univ.filter fun j : Fin d ↦
                yNeg j ≠ (n : ℝ) ∧ yNeg j ≠ -(n : ℝ)).card ≤ m := by
              have := Finset.card_le_card hsubNeg
              rw [Finset.card_erase_of_mem hj₀] at this; omega
            let t : ℝ := (y j₀ + (n : ℝ)) / (2 * (n : ℝ))
            have ht0 : 0 ≤ t := div_nonneg (by linarith [(hy j₀).1]) (by positivity)
            have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(hy j₀).2])
            have hcomb : t • WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) yPos H) +
                (1 - t) • WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) yNeg H) =
                WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y H) := by
              ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.snoc_last]
                ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
                  yPos, yNeg]
                by_cases h : j = j₀
                · subst h; simp only [Function.update_self, t]; field_simp; ring
                · simp only [Function.update_of_ne h]; ring
            rw [← hcomb]
            exact (convex_convexHull ℝ _) (ihm yPos hyPos hcardPos) (ihm yNeg hyNeg hcardNeg)
              ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
      exact hind d y hy (le_trans (Finset.card_filter_le _ _) (by simp))
    rcases eq_or_lt_of_le hz.1 with hz0 | hz_pos
    · have hp0 : p = 0 := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact hz0.symm
        · have hj := hcoord j
          rw [← hz0, zero_div] at hj
          exact abs_nonpos_iff.mp hj
      rwa [hp0]
    · let t : ℝ := z / H
      have ht0 : 0 ≤ t := div_nonneg hz.1 hH_pos.le
      have ht1 : t ≤ 1 := (div_le_one hH_pos).mpr hz.2
      let y : Fin d → ℝ := fun j ↦ t⁻¹ * p j.castSucc
      have hy : ∀ j, y j ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := fun j ↦ by
        rw [Set.mem_Icc, ← abs_le]
        dsimp only [y]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (div_pos hz_pos hH_pos))]
        have hj := hcoord j
        rw [inv_mul_le_iff₀ (div_pos hz_pos hH_pos)]
        calc |p j.castSucc| ≤ z / ((d : ℝ) * (n : ℝ)) := hj
          _ = (z / H) * (n : ℝ) := by dsimp [H]; field_simp
      have hp_eq : t • WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y H) +
          (1 - t) • (0 : EuclideanSpace ℝ (Fin (d + 1))) = p := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
            Fin.snoc_last, mul_zero, add_zero, t]
          exact div_mul_cancel₀ z hH_pos.ne'
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
            Fin.snoc_castSucc, mul_zero, add_zero, y]
          rw [← mul_assoc, mul_inv_cancel₀ (div_pos hz_pos hH_pos).ne', one_mul]
      rw [← hp_eq]
      exact (convex_convexHull ℝ _) (hbase_mem y hy) h0_mem
        ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hmeas_equiv :
      MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  let splitEquiv : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have hsplit : MeasurePreserving splitEquiv volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  let S : Set (ℝ × (Fin d → ℝ)) :=
    {q | q.1 ∈ Set.Icc 0 H ∧ ∀ j : Fin d, q.2 j ∈ Set.Icc (-(q.1 / ((d : ℝ) * (n : ℝ))))
      (q.1 / ((d : ℝ) * (n : ℝ)))}
  have hS_meas : MeasurableSet S := by
    have heq : S = (Set.Icc (0 : ℝ) H ×ˢ Set.univ) ∩
        ⋂ j : Fin d, {q : ℝ × (Fin d → ℝ) | -(q.1 / ((d : ℝ) * (n : ℝ))) ≤ q.2 j} ∩
          {q : ℝ × (Fin d → ℝ) | q.2 j ≤ q.1 / ((d : ℝ) * (n : ℝ))} := by
      ext q; simp [S, Set.mem_Icc]
    rw [heq]
    refine (measurableSet_Icc.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun j ↦ ?_)
    exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hpre_S : pyr = (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm ⁻¹' (splitEquiv ⁻¹' S) := by
    ext p
    simp only [pyr, S, splitEquiv, Set.mem_preimage, Set.mem_ofPred_eq,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply,
      Fin.succAbove_last, abs_le, Set.mem_Icc]
    rfl
  have hvol_pyr : volume.real pyr =
      ((d : ℝ) / ((d : ℝ) + 1)) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := by
    rw [hpre_S, Measure.real, hmeas_equiv.measure_preimage_equiv, hsplit.measure_preimage_equiv,
      Measure.prod_apply hS_meas]
    have hslice (z : ℝ) :
        volume (Prod.mk z ⁻¹' S) =
          if z ∈ Set.Icc 0 H then ENNReal.ofReal ((2 * z / ((d : ℝ) * (n : ℝ))) ^ d) else 0 := by
      split_ifs with hz
      · have hpre_z : Prod.mk z ⁻¹' S =
            Set.Icc (fun _ : Fin d ↦ -(z / ((d : ℝ) * (n : ℝ))))
              (fun _ : Fin d ↦ z / ((d : ℝ) * (n : ℝ))) := by
          ext y
          simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, forall_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩
        rw [hpre_z, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_pow (mul_nonneg zero_le_two (div_nonneg hz.1 (by positivity)))]
        congr 2; ring
      · have hemp : Prod.mk z ⁻¹' S = ∅ := by
          ext y
          simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          exact fun h ↦ absurd h hz
        rw [hemp, measure_empty]
    simp_rw [hslice]
    have hae : (fun z : ℝ ↦ if z ∈ Set.Icc 0 H then
          ENNReal.ofReal ((2 * z / ((d : ℝ) * (n : ℝ))) ^ d) else 0) =ᵐ[volume]
        (Set.Ioc 0 H).indicator (fun z ↦ ENNReal.ofReal ((2 * z / ((d : ℝ) * (n : ℝ))) ^ d)) := by
      filter_upwards [Ioc_ae_eq_Icc] with z hz
      by_cases hmem : z ∈ Set.Icc 0 H
      · have hmem' : z ∈ Set.Ioc 0 H := hz.mpr hmem
        simp [hmem, hmem']
      · have hmem' : z ∉ Set.Ioc 0 H := fun h ↦ hmem (hz.mp h)
        simp [hmem, hmem']
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦
          pow_nonneg (div_nonneg (mul_nonneg zero_le_two hz.1.le) (by positivity)) d),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun z hz ↦
        pow_nonneg (div_nonneg (mul_nonneg zero_le_two hz.1.le) (by positivity)) d),
      ← intervalIntegral.integral_of_le hH_pos.le]
    have hint_val : ∫ z in (0 : ℝ)..H, (2 * z / ((d : ℝ) * (n : ℝ))) ^ d =
        (2 / ((d : ℝ) * (n : ℝ))) ^ d * (H ^ (d + 1) / ((d : ℝ) + 1)) := by
      have hfn : (fun z : ℝ ↦ (2 * z / ((d : ℝ) * (n : ℝ))) ^ d) =
          fun z : ℝ ↦ (2 / ((d : ℝ) * (n : ℝ))) ^ d * z ^ d := by
        ext z; rw [← mul_pow]; congr 1; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      simp
    rw [hint_val]
    dsimp only [H]
    rw [div_pow, mul_pow, mul_pow, pow_add, pow_one, ← pow_mul]
    have hd_cancel : (d : ℝ) ^ d * ((d : ℝ) ^ d)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero d hd_pos.ne')
    have hn_cancel : (n : ℝ) ^ (2 * (d + 1)) * ((n : ℝ) ^ d)⁻¹ = (n : ℝ) ^ d * (n : ℝ) ^ 2 := by
      rw [show 2 * (d + 1) = d + d + 2 by omega, pow_add, pow_add,
        mul_right_comm ((n : ℝ) ^ d * (n : ℝ) ^ d), mul_assoc ((n : ℝ) ^ d),
        mul_inv_cancel₀ (pow_ne_zero d hn_pos.ne'), mul_one]
    calc (2 : ℝ) ^ d / ((d : ℝ) ^ d * (n : ℝ) ^ d) *
          ((d : ℝ) ^ d * (d : ℝ) * (n : ℝ) ^ (2 * (d + 1)) / ((d : ℝ) + 1))
        = ((d : ℝ) / ((d : ℝ) + 1)) * (2 : ℝ) ^ d *
            ((d : ℝ) ^ d * ((d : ℝ) ^ d)⁻¹) * ((n : ℝ) ^ (2 * (d + 1)) * ((n : ℝ) ^ d)⁻¹) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
      _ = ((d : ℝ) / ((d : ℝ) + 1)) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := by
            rw [hd_cancel, hn_cancel, mul_pow]; ring
  calc ((d : ℝ) / ((d : ℝ) + 1)) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2
      = volume.real pyr := hvol_pyr.symm
    _ ≤ volume.real (paraboloidPolytope d n) :=
        measureReal_mono hpyr_sub
          ((paraboloidPointSet d n).finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

/-- Tightness of Andrews' theorem (`\label{thm:volume-vertex-tight}`): in dimension `D = d + 1`,
there exists `C_D > 0` such that `Vol(P)^((D - 1) / (D + 1)) ≤ C_D * |vert(P)|` for all
paraboloid lattice polytopes `P = paraboloidPolytope d n`. -/
theorem andrews_theorem_tight (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (volume.real (paraboloidPolytope d n)) ^
          ((((d + 1 : ℕ) : ℝ) - 1) / (((d + 1 : ℕ) : ℝ) + 1)) ≤
        C * (vertexCount (paraboloidPolytope d n) : ℝ) := by
  let A : ℝ := ((d : ℝ) + 1) * (2 : ℝ) ^ d
  have hA_pos : 0 < A := by positivity
  let exp : ℝ := (d : ℝ) / ((d : ℝ) + 2)
  have hexp_nn : 0 ≤ exp := by positivity
  refine ⟨A ^ exp, Real.rpow_pos_of_pos hA_pos exp, fun n ↦ ?_⟩
  have hexp_eq : (((d + 1 : ℕ) : ℝ) - 1) / (((d + 1 : ℕ) : ℝ) + 1) = exp := by
    push_cast [exp]; ring
  rw [hexp_eq, vertexCount_paraboloidPolytope]
  have hvol_le : volume.real (paraboloidPolytope d n) ≤ A * (n : ℝ) ^ (d + 2) := by
    calc volume.real (paraboloidPolytope d n)
        ≤ (d : ℝ) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := volume_paraboloidPolytope_le d n
      _ ≤ ((d : ℝ) + 1) * (2 * (n : ℝ)) ^ d * (n : ℝ) ^ 2 := by gcongr; linarith
      _ = A * (n : ℝ) ^ (d + 2) := by
          dsimp only [A]
          rw [mul_pow, pow_add]
          ring
  have hrpow_le : (volume.real (paraboloidPolytope d n)) ^ exp ≤
      (A * (n : ℝ) ^ (d + 2)) ^ exp :=
    Real.rpow_le_rpow measureReal_nonneg hvol_le hexp_nn
  have hsplit : (A * (n : ℝ) ^ (d + 2)) ^ exp = A ^ exp * ((n : ℝ) ^ (d + 2)) ^ exp :=
    Real.mul_rpow hA_pos.le (by positivity)
  have hnpow : ((n : ℝ) ^ (d + 2)) ^ exp = (n : ℝ) ^ d := by
    rw [← Real.rpow_natCast (n : ℝ) (d + 2), ← Real.rpow_mul (Nat.cast_nonneg n),
      ← Real.rpow_natCast (n : ℝ) d]
    congr 1
    push_cast [exp]
    field_simp
  have hn_le : (n : ℝ) ^ d ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d := by
    refine pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ d
    exact_mod_cast (by omega : n ≤ 2 * n + 1)
  calc (volume.real (paraboloidPolytope d n)) ^ exp
      ≤ (A * (n : ℝ) ^ (d + 2)) ^ exp := hrpow_le
    _ = A ^ exp * (n : ℝ) ^ d := by rw [hsplit, hnpow]
    _ ≤ A ^ exp * (((2 * n + 1) ^ d : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left hn_le (Real.rpow_nonneg hA_pos.le exp)

end ParaboloidVolume

/-! ### 3. Integer grid cube example (`{1, ..., n}^d`) -/

section GridCube

/-- The finite integer grid `{1, ..., n}^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gridCubePointSet (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ)).image zLatticeVec

theorem card_gridCubePointSet (d n : ℕ) : (gridCubePointSet d n).card = n ^ d := by
  rw [gridCubePointSet, Finset.card_image_of_injective _ (zLatticeVec_injective d),
    Fintype.card_piFinset]
  have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by
    rw [Int.card_Icc]; omega
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For `n ≥ 1`, the convex hull of `{1, ..., n}^d` is the cube `[1, n]^d`, with volume
`(n - 1)^d ≤ (n + 1)^d`. -/
theorem volume_convexHull_gridCubePointSet {d n : ℕ} (hn : 1 ≤ n) :
    volume.real (convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d)))) =
      ((n - 1 : ℕ) : ℝ) ^ d ∧
    volume.real (convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ((n + 1 : ℕ) : ℝ) ^ d := by
  let boxSet : Set (EuclideanSpace ℝ (Fin d)) :=
    {p | ∀ i : Fin d, p i ∈ Set.Icc (1 : ℝ) (n : ℝ)}
  have hbox_conv : Convex ℝ boxSet := by
    intro p hp q hq u v hu hv huv i
    have hp1 : 1 ≤ p.ofLp i := (hp i).1
    have hp2 : p.ofLp i ≤ (n : ℝ) := (hp i).2
    have hq1 : 1 ≤ q.ofLp i := (hq i).1
    have hq2 : q.ofLp i ≤ (n : ℝ) := (hq i).2
    change u * p.ofLp i + v * q.ofLp i ∈ Set.Icc (1 : ℝ) (n : ℝ)
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) = (u + v) * 1 := by rw [huv, one_mul]
        _ = u * 1 + v * 1 := by ring
        _ ≤ u * p.ofLp i + v * q.ofLp i := by gcongr
    · calc u * p.ofLp i + v * q.ofLp i ≤ u * (n : ℝ) + v * (n : ℝ) := by gcongr
        _ = (u + v) * (n : ℝ) := by ring
        _ = (n : ℝ) := by rw [huv, one_mul]
  have hsub1 : convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d))) ⊆ boxSet := by
    refine convexHull_min ?_ hbox_conv
    intro p hp i
    rw [Finset.mem_coe, gridCubePointSet, Finset.mem_image] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [Fintype.mem_piFinset] at hk
    have hi := Finset.mem_Icc.mp (hk i)
    simp only [zLatticeVec_apply, Set.mem_Icc]
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  have hsub2 : boxSet ⊆ convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d))) := by
    intro p hp
    have hind : ∀ m : ℕ, ∀ q : EuclideanSpace ℝ (Fin d), (∀ i, q i ∈ Set.Icc (1 : ℝ) (n : ℝ)) →
        (Finset.univ.filter fun i : Fin d ↦ q i ≠ 1 ∧ q i ≠ (n : ℝ)).card ≤ m →
        q ∈ convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d))) := by
      intro m
      induction m with
      | zero =>
        intro q hq hcard
        have heq_end : ∀ i : Fin d, q i = 1 ∨ q i = (n : ℝ) := by
          intro i
          by_contra hnot; push Not at hnot
          have hemp : (Finset.univ.filter fun j : Fin d ↦ q j ≠ 1 ∧ q j ≠ (n : ℝ)) = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          have hmem : i ∈ (Finset.univ.filter fun j : Fin d ↦ q j ≠ 1 ∧ q j ≠ (n : ℝ)) := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hnot⟩
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        let k : Fin d → ℤ := fun i ↦ if q i = 1 then 1 else (n : ℤ)
        have hk_grid : k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ) := by
          rw [Fintype.mem_piFinset]; intro i; dsimp only [k]; split_ifs <;> simp [hn]
        have hq_eq : zLatticeVec k = q := by
          ext i; simp only [zLatticeVec_apply, k]
          split_ifs with h1
          · simp [h1]
          · have hn' := (heq_end i).resolve_left h1; simp [hn']
        rw [← hq_eq]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk_grid))
      | succ m ihm =>
        intro q hq hcard
        by_cases h0 : (Finset.univ.filter fun i : Fin d ↦ q i ≠ 1 ∧ q i ≠ (n : ℝ)).card ≤ m
        · exact ihm q hq h0
        · have hpos :
              0 < (Finset.univ.filter fun i : Fin d ↦ q i ≠ 1 ∧ q i ≠ (n : ℝ)).card :=
            by omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
          have hi₀_ne : q i₀ ≠ 1 ∧ q i₀ ≠ (n : ℝ) := (Finset.mem_filter.mp hi₀).2
          let q₁ : EuclideanSpace ℝ (Fin d) :=
            WithLp.toLp 2 (Function.update (WithLp.ofLp q) i₀ 1)
          let qₙ : EuclideanSpace ℝ (Fin d) :=
            WithLp.toLp 2 (Function.update (WithLp.ofLp q) i₀ (n : ℝ))
          have hq₁ : ∀ i, q₁ i ∈ Set.Icc (1 : ℝ) (n : ℝ) := fun i ↦ by
            dsimp only [q₁]; by_cases h : i = i₀
            · subst h; simp [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
            · simpa [h] using hq i
          have hqₙ : ∀ i, qₙ i ∈ Set.Icc (1 : ℝ) (n : ℝ) := fun i ↦ by
            dsimp only [qₙ]; by_cases h : i = i₀
            · subst h; simp [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
            · simpa [h] using hq i
          have hsub₁ : (Finset.univ.filter fun i : Fin d ↦ q₁ i ≠ 1 ∧ q₁ i ≠ (n : ℝ)) ⊆
              (Finset.univ.filter fun i : Fin d ↦ q i ≠ 1 ∧ q i ≠ (n : ℝ)).erase i₀ := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            have hi_ne : i ≠ i₀ := fun h ↦ by subst h; simp [q₁] at hi'
            rw [Finset.mem_erase]
            refine ⟨hi_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
            simpa [q₁, hi_ne] using hi'
          have hsubₙ : (Finset.univ.filter fun i : Fin d ↦ qₙ i ≠ 1 ∧ qₙ i ≠ (n : ℝ)) ⊆
              (Finset.univ.filter fun i : Fin d ↦ q i ≠ 1 ∧ q i ≠ (n : ℝ)).erase i₀ := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            have hi_ne : i ≠ i₀ := fun h ↦ by subst h; simp [qₙ] at hi'
            rw [Finset.mem_erase]
            refine ⟨hi_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
            simpa [qₙ, hi_ne] using hi'
          have hcard₁ :
              (Finset.univ.filter fun i : Fin d ↦ q₁ i ≠ 1 ∧ q₁ i ≠ (n : ℝ)).card ≤ m := by
            have := Finset.card_le_card hsub₁; rw [Finset.card_erase_of_mem hi₀] at this; omega
          have hcardₙ :
              (Finset.univ.filter fun i : Fin d ↦ qₙ i ≠ 1 ∧ qₙ i ≠ (n : ℝ)).card ≤ m := by
            have := Finset.card_le_card hsubₙ; rw [Finset.card_erase_of_mem hi₀] at this; omega
          by_cases hn1 : n = 1
          · subst hn1
            have hq_eq1 : q i₀ = 1 := le_antisymm (by simpa using (hq i₀).2) (hq i₀).1
            exact False.elim (hi₀_ne.1 hq_eq1)
          · have hden : (0 : ℝ) < (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
              linarith
            let t : ℝ := ((n : ℝ) - q i₀) / ((n : ℝ) - 1)
            have ht0 : 0 ≤ t := div_nonneg (by linarith [(hq i₀).2]) hden.le
            have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [(hq i₀).1])
            have hcomb : t • q₁ + (1 - t) • qₙ = q := by
              ext i
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q₁, qₙ]
              by_cases h : i = i₀
              · subst h; simp only [Function.update_self, t]; field_simp; ring
              · simp only [Function.update_of_ne h]; ring
            rw [← hcomb]
            exact (convex_convexHull ℝ _) (ihm q₁ hq₁ hcard₁) (ihm qₙ hqₙ hcardₙ)
              ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    exact hind d p hp (le_trans (Finset.card_filter_le _ _) (by simp))
  have heq : convexHull ℝ (gridCubePointSet d n : Set (EuclideanSpace ℝ (Fin d))) = boxSet :=
    Subset.antisymm hsub1 hsub2
  have hvol : volume.real boxSet = ((n - 1 : ℕ) : ℝ) ^ d := by
    have hle : (fun _ : Fin d ↦ (1 : ℝ)) ≤ fun _ : Fin d ↦ (n : ℝ) := fun _ ↦ by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact this
    rw [volume_real_euclid_box (fun _ ↦ 1) (fun _ ↦ (n : ℝ)) hle]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
  refine ⟨heq ▸ hvol, ?_⟩
  rw [heq, hvol]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n - 1 ≤ n + 1)) d

end GridCube

end Papers.arxiv_2606_30856
