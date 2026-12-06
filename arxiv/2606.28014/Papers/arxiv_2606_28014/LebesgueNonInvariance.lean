module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_28014.JacobianDeterminants

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Null-Measure Boundaries and Lebesgue Non-Invariance

Formalization of the null-measure hyperplane boundary lemmas and Corollary 12.2 of Joe Fox and
Thomas Garrity, *The Natural Extension for the Triangle Map (a Multi-dimensional Continued
Fraction) with An Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 2187–2192), proved under standard Lean axioms.

## Main declarations

- **Null-measure boundaries**: `volume_linear_eq_zero`, `volume_affineSimplexDiag_eq_zero`,
  `volume_affineSimplex_diff_iUnion_fastDomain_eq_zero`, `volume_affineTriDiag_eq_zero`,
  `volume_affineNablaDiag_eq_zero`, `volume_affineNablaZero_diff_iUnion_fastDom_eq_zero`,
  `volume_affineNablaZero_diff_iUnion_fastImg_eq_zero`.
- **Lebesgue non-invariance (Corollary 12.2)**:
  `exists_measurableSet_volume_preimage_affineBaseTriMap_ne`,
  `not_measurePreserving_volume_affineBaseTriMap`,
  `exists_measurableSet_volume_preimage_affineBaseFastMap_ne`,
  `not_measurePreserving_volume_affineBaseFastMap`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Section 12):
- Corollary 12.2 (lines 2187–2192): Lebesgue measure on $\triangle_m^A$ is not invariant under
  $T$ or $G$.
-/

public section

namespace Papers.arxiv_2606_28014

open MeasureTheory
open scoped BigOperators ENNReal Pointwise Topology

/-! ## Null-Measure Hyperplane Boundaries -/

section NullBoundaries

/-- Any affine hyperplane $\{x \in E \mid \varphi(x) = c\}$ cut out by a nonzero linear
functional on a finite-dimensional real normed space has Lebesgue measure zero. -/
theorem volume_linear_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (φ : E →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    volume {x : E | φ x = c} = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : E, φ v ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  let x₀ : E := (c / φ v) • v
  have hx₀ : φ x₀ = c := by simp [x₀, map_smul, smul_eq_mul, div_mul_cancel₀ c hv]
  let s : AffineSubspace ℝ E := AffineSubspace.mk' x₀ (LinearMap.ker φ)
  have hset : {x : E | φ x = c} = (s : Set E) := by
    ext x
    simp only [Set.mem_ofPred_eq, s, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, LinearMap.mem_ker, map_sub, hx₀, sub_eq_zero]
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : x₀ + v ∈ (s : Set E) := by rw [htop]; trivial
    rw [← hset] at hmem
    simp only [Set.mem_ofPred_eq, map_add, hx₀] at hmem
    exact hv (by linarith)
  rw [hset]
  exact Measure.addHaar_affineSubspace volume s hne

private lemma volume_prod_eq_zero_of_fiber_eq_zero {m : ℕ}
    {S : Set ((Fin m → ℝ) × (Fin m → ℝ))} (hSm : MeasurableSet S)
    (hS : ∀ t, volume (Prod.mk t ⁻¹' S) = 0) : volume S = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  simp [hS]

private lemma measurableSet_linear_eq {m : ℕ} (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    MeasurableSet {x : Fin m → ℝ | φ x = c} :=
  isClosed_eq φ.continuous_of_finiteDimensional continuous_const |>.measurableSet

private lemma volume_sum_weighted_eq_zero {m : ℕ} {w : Fin m → ℝ}
    (hw : ∃ i, w i ≠ 0) (c : ℝ) :
    volume {u : Fin m → ℝ | ∑ i, w i * u i = c} = 0 := by
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ i, w i * u i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  obtain ⟨i, hi⟩ := hw
  have hφ : φ ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 (Pi.single i 1)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (by simp)] at hval
    simp only [Pi.single_eq_same, mul_one] at hval
    exact hi hval
  exact volume_linear_eq_zero φ hφ c

/-- The diagonal boundary $\triangle_D^A(m)$ has Lebesgue measure zero. -/
theorem volume_affineSimplexDiag_eq_zero (m : ℕ) [NeZero m] :
    volume (affineSimplexDiag m) = 0 := by
  let w : Fin m → ℝ := fun i ↦ (if i = 0 then (1 : ℝ) else 0) +
    (if i = affineIdxLast m then 1 else 0)
  have hw0 : w 0 ≠ 0 := by
    dsimp [w]; split_ifs <;> norm_num
  have hsub : affineSimplexDiag m ⊆ {t : Fin m → ℝ | ∑ i, w i * t i = 1} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ht.2.symm
  exact measure_mono_null hsub (volume_sum_weighted_eq_zero ⟨0, hw0⟩ 1)

/-- The complement $\triangle_m^A \setminus \bigcup_n \mathrm{Domain}(G_n^A)$ has Lebesgue
measure zero. -/
theorem volume_affineSimplex_diff_iUnion_fastDomain_eq_zero (m : ℕ) [NeZero m] :
    volume (affineSimplex m \ ⋃ n, affineBaseFastDomain m n) = 0 := by
  let H : ℕ → Set (Fin m → ℝ) :=
    fun n ↦ {t : Fin m → ℝ | t 0 + ((n : ℝ) + 1) * t (affineIdxLast m) = 1}
  have hsub : affineSimplex m \ ⋃ n, affineBaseFastDomain m n ⊆ ⋃ n, H n := by
    intro t ⟨ht, hnot⟩
    have hlast : 0 < t (affineIdxLast m) := affineSimplex_pos ht (affineIdxLast m)
    have hpos : 0 < 1 - t 0 := sub_pos.mpr (affineSimplex_lt_one ht 0)
    let k : ℕ := ⌊(1 - t 0) / t (affineIdxLast m)⌋₊
    have hle : (k : ℝ) * t (affineIdxLast m) ≤ 1 - t 0 :=
      (le_div_iff₀ hlast).mp (Nat.floor_le (div_nonneg hpos.le hlast.le))
    have hlt : 1 - t 0 < ((k : ℝ) + 1) * t (affineIdxLast m) :=
      (div_lt_iff₀ hlast).mp (Nat.lt_floor_add_one _)
    have heq : (k : ℝ) * t (affineIdxLast m) = 1 - t 0 := by
      by_contra hne
      have hlt0 : (k : ℝ) * t (affineIdxLast m) < 1 - t 0 := lt_of_le_of_ne hle hne
      exact hnot (Set.mem_iUnion.mpr
        ⟨k, mem_affineBaseFastDomain_iff.mpr ⟨ht, by linarith, by linarith⟩⟩)
    have hkpos : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      rw [hk', Nat.cast_zero, zero_mul] at heq
      linarith
    refine Set.mem_iUnion.mpr ⟨k - 1, ?_⟩
    simp only [H, Set.mem_ofPred_eq]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [hcast]; linarith
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  let w : Fin m → ℝ := fun i ↦ (if i = 0 then (1 : ℝ) else 0) +
    (if i = affineIdxLast m then ((n : ℝ) + 1) else 0)
  have hw0 : w 0 ≠ 0 := by
    dsimp [w]; split_ifs <;> positivity
  have hHeq : H n = {t : Fin m → ℝ | ∑ i, w i * t i = 1} := by
    ext t
    simp only [H, Set.mem_ofPred_eq, w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hHeq]
  exact volume_sum_weighted_eq_zero ⟨0, hw0⟩ 1

/-- The affine domain diagonal $\tilde{\triangle}_D^A(N)$ has Lebesgue measure zero. -/
theorem volume_affineTriDiag_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affineTriDiag m N) = 0 := by
  have hsub : affineTriDiag m N ⊆ affineSimplexDiag m ×ˢ (Set.univ : Set (Fin m → ℝ)) :=
    fun _ hq ↦ ⟨hq.2, trivial⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_affineSimplexDiag_eq_zero m, zero_mul]

/-- The affine codomain diagonal $\tilde{\nabla}_D^A(N)$ has Lebesgue measure zero. -/
theorem volume_affineNablaDiag_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affineNablaDiag m N) = 0 := by
  have hmeas : MeasurableSet (affineNablaDiag m N) := by
    have heq : affineNablaDiag m N = affinePartSpace m N ∩
        {q : (Fin m → ℝ) × (Fin m → ℝ) | N - ∑ i, q.1 i * q.2 i = q.2 (affineIdxLast m)} := rfl
    rw [heq]
    refine (isOpen_affinePartSpace N).measurableSet.inter ?_
    have hcont : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ N - ∑ i, q.1 i * q.2 i) := by
      fun_prop
    exact (isClosed_eq hcont
      ((continuous_apply (affineIdxLast m)).comp continuous_snd)).measurableSet
  refine volume_prod_eq_zero_of_fiber_eq_zero hmeas fun t ↦ ?_
  by_cases ht : t ∈ affineSimplex m
  · let w : Fin m → ℝ := fun i ↦ if i = affineIdxLast m then 1 + t i else t i
    have hw : w (affineIdxLast m) ≠ 0 := by
      simp only [w, ↓reduceIte]; linarith [affineSimplex_pos ht (affineIdxLast m)]
    have hsub : Prod.mk t ⁻¹' affineNablaDiag m N ⊆ {u : Fin m → ℝ | ∑ i, w i * u i = N} := by
      intro u hu
      have heq : N - ∑ i, t i * u i = u (affineIdxLast m) := hu.2
      simp only [Set.mem_ofPred_eq, w]
      have hsum : ∑ i, (if i = affineIdxLast m then 1 + t i else t i) * u i =
          u (affineIdxLast m) + ∑ i, t i * u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (affineIdxLast m)),
          ← Finset.add_sum_erase _ (fun i ↦ t i * u i) (Finset.mem_univ (affineIdxLast m))]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase (affineIdxLast m),
            (if i = affineIdxLast m then 1 + t i else t i) * u i =
            ∑ i ∈ Finset.univ.erase (affineIdxLast m), t i * u i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦
            (Finset.ne_of_mem_erase hi h).elim]
        rw [hrest]; ring
      rw [hsum]; linarith
    exact measure_mono_null hsub (volume_sum_weighted_eq_zero ⟨affineIdxLast m, hw⟩ N)
  · have hemp : Prod.mk t ⁻¹' affineNablaDiag m N = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hu; exact ht hu.1.1
    rw [hemp, measure_empty]

/-- The complement $\tilde{\nabla}_0^A(N) \setminus \bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$
has Lebesgue measure zero. -/
theorem volume_affineNablaZero_diff_iUnion_fastDom_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affineNablaZero m N \ ⋃ n, affineFastDom m N n) = 0 := by
  have hsub : affineNablaZero m N \ ⋃ n, affineFastDom m N n ⊆
      (affineSimplex m \ ⋃ n, affineBaseFastDomain m n) ×ˢ (Set.univ : Set (Fin m → ℝ)) := by
    intro q ⟨hq, hnot⟩
    refine ⟨⟨hq.1.1, fun hmem ↦ ?_⟩, trivial⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact hnot (Set.mem_iUnion.mpr ⟨n, mem_affineFastDom_iff.mpr ⟨hq, hn⟩⟩)
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_affineSimplex_diff_iUnion_fastDomain_eq_zero m, zero_mul]

/-- The complement $\tilde{\nabla}_0^A(N) \setminus \bigcup_n \mathrm{Image}(\tilde{G}_n^A)$
has Lebesgue measure zero. -/
theorem volume_affineNablaZero_diff_iUnion_fastImg_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affineNablaZero m N \ ⋃ n, affineFastImg m N n) = 0 := by
  by_cases hm : 2 ≤ m
  · let H : ℕ → Set ((Fin m → ℝ) × (Fin m → ℝ)) := fun n ↦
      {q | q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m) = 0}
    have hsub : affineNablaZero m N \ ⋃ n, affineFastImg m N n ⊆ ⋃ n, H n := by
      intro q ⟨hq, hnot⟩
      have hlast : 0 < q.2 (affineIdxLast m) := hq.1.2.1 (affineIdxLast m)
      have hprev : 0 < q.2 ⟨m - 2, by omega⟩ := hq.1.2.1 ⟨m - 2, by omega⟩
      let k : ℕ := ⌊q.2 ⟨m - 2, by omega⟩ / q.2 (affineIdxLast m)⌋₊
      have hle : (k : ℝ) * q.2 (affineIdxLast m) ≤ q.2 ⟨m - 2, by omega⟩ :=
        (le_div_iff₀ hlast).mp (Nat.floor_le (div_nonneg hprev.le hlast.le))
      have hlt : q.2 ⟨m - 2, by omega⟩ < ((k : ℝ) + 1) * q.2 (affineIdxLast m) :=
        (div_lt_iff₀ hlast).mp (Nat.lt_floor_add_one _)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [H, Set.mem_ofPred_eq]
      by_contra hne
      have hpos : 0 < q.2 ⟨m - 2, by omega⟩ - (k : ℝ) * q.2 (affineIdxLast m) :=
        lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hne)
      exact hnot (Set.mem_iUnion.mpr
        ⟨k, (mem_affineFastImg_of_two_le hm).mpr ⟨hq, hpos, by linarith⟩⟩)
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hHmeas : MeasurableSet (H n) :=
      (isClosed_eq (((continuous_apply (⟨m - 2, by omega⟩ : Fin m)).comp continuous_snd).sub
        (continuous_const.mul ((continuous_apply (affineIdxLast m)).comp continuous_snd)))
        continuous_const).measurableSet
    refine volume_prod_eq_zero_of_fiber_eq_zero hHmeas fun t ↦ ?_
    let w : Fin m → ℝ := fun i ↦ (if i = ⟨m - 2, by omega⟩ then (1 : ℝ) else 0) +
      (if i = affineIdxLast m then -(n : ℝ) else 0)
    have hne_idx : (⟨m - 2, by omega⟩ : Fin m) ≠ affineIdxLast m := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hw : w ⟨m - 2, by omega⟩ ≠ 0 := by simp [w, hne_idx]
    have hfib : Prod.mk t ⁻¹' H n = {u : Fin m → ℝ | ∑ i, w i * u i = 0} := by
      ext u
      simp only [Set.mem_preimage, H, Set.mem_ofPred_eq, w, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul,
        sub_eq_add_neg]
    rw [hfib]
    exact volume_sum_weighted_eq_zero ⟨⟨m - 2, by omega⟩, hw⟩ 0
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    let H : ℕ → Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := fun n ↦
      {q ∈ affineNablaZero 1 N | N - q.1 0 * q.2 0 = ((n : ℝ) + 1) * q.2 0}
    have hsub : affineNablaZero 1 N \ ⋃ n, affineFastImg 1 N n ⊆ ⋃ n, H n := by
      intro q ⟨hq, hnot⟩
      have hu0 : 0 < q.2 0 := hq.1.2.1 0
      have hrem : q.2 0 < N - q.1 0 * q.2 0 := by
        simpa [affineIdxLast_one, Fin.sum_univ_one] using hq.2
      let k : ℕ := ⌊(N - q.1 0 * q.2 0 - q.2 0) / q.2 0⌋₊
      have hle : (k : ℝ) * q.2 0 ≤ N - q.1 0 * q.2 0 - q.2 0 :=
        (le_div_iff₀ hu0).mp (Nat.floor_le (div_nonneg (by linarith) hu0.le))
      have hlt : N - q.1 0 * q.2 0 - q.2 0 < ((k : ℝ) + 1) * q.2 0 :=
        (div_lt_iff₀ hu0).mp (Nat.lt_floor_add_one _)
      refine Set.mem_iUnion.mpr ⟨k, hq, ?_⟩
      by_contra hne
      have hlo : 0 < (N - q.1 0 * q.2 0) - ((k : ℝ) + 1) * q.2 0 := by
        have hge : ((k : ℝ) + 1) * q.2 0 ≤ N - q.1 0 * q.2 0 := by linarith
        exact sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm hne))
      have hhi : (N - q.1 0 * q.2 0) - ((k : ℝ) + 2) * q.2 0 < 0 := by linarith
      have hmem : q ∈ affineFastImg 1 N k := by
        rw [affineFastImg_def]; simp only [Nat.not_ofNat_le_one, ↓reduceDIte, Set.mem_ofPred_eq,
          Fin.sum_univ_one, affineIdxLast_one]
        exact ⟨hq.1, hlo, hhi⟩
      exact hnot (Set.mem_iUnion.mpr ⟨k, hmem⟩)
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hHmeas : MeasurableSet (H n) := by
      have hHeq : H n = affineNablaZero 1 N ∩
          {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) | N - q.1 0 * q.2 0 = ((n : ℝ) + 1) * q.2 0} := by
        ext q; simp [H]
      rw [hHeq]
      refine (isOpen_affineNablaZero N).measurableSet.inter ?_
      have hc1 : Continuous (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ N - q.1 0 * q.2 0) :=
        continuous_const.sub (((continuous_apply 0).comp continuous_fst).mul
          ((continuous_apply 0).comp continuous_snd))
      have hc2 : Continuous (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ((n : ℝ) + 1) * q.2 0) :=
        continuous_const.mul ((continuous_apply 0).comp continuous_snd)
      exact (isClosed_eq hc1 hc2).measurableSet
    refine volume_prod_eq_zero_of_fiber_eq_zero hHmeas fun t ↦ ?_
    by_cases ht : t ∈ affineSimplex 1
    · let w : Fin 1 → ℝ := fun _ ↦ t 0 + ((n : ℝ) + 1)
      have hw : w 0 ≠ 0 := by
        have := affineSimplex_pos ht 0; dsimp [w]; positivity
      have hfib : Prod.mk t ⁻¹' H n ⊆ {u : Fin 1 → ℝ | ∑ i, w i * u i = N} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, w]
        have := hu.2; linarith
      exact measure_mono_null hfib (volume_sum_weighted_eq_zero ⟨0, hw⟩ N)
    · have hemp : Prod.mk t ⁻¹' H n = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hu; exact ht hu.1.1.1
      rw [hemp, measure_empty]

end NullBoundaries

/-! ## Lebesgue Non-Invariance for Base Maps (Corollary 12.2) -/

section NonInvariance

private lemma injOn_affineBaseStepZero (m : ℕ) [NeZero m] :
    Set.InjOn (affineBaseStepZero m) (affineSimplexZero m) := by
  intro t ht s hs hts
  have ht0 : 0 < t 0 := affineSimplex_pos ht.1 0
  have hs0 : 0 < s 0 := affineSimplex_pos hs.1 0
  have hlast := congrFun hts (affineIdxLast m)
  rw [affineBaseStepZero_last, affineBaseStepZero_last] at hlast
  have h0 : t 0 = s 0 := by
    have h1 : (1 - t 0) * s 0 = (1 - s 0) * t 0 := by
      have := congrArg (· * (t 0 * s 0)) hlast
      field_simp at this; linarith
    linarith
  ext i
  by_cases hi : i = 0
  · subst hi; exact h0
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
    let j : Fin m := ⟨i.1 - 1, by omega⟩
    have hj : j.1 + 1 < m := by simp [j]; omega
    have hcoord := congrFun hts j
    rw [affineBaseStepZero_apply, affineBaseStepZero_apply] at hcoord
    simp only [hj, ↓reduceDIte] at hcoord
    rw [h0] at hcoord
    have hidx : (⟨j.1 + 1, hj⟩ : Fin m) = i := Fin.ext (by simp [j]; omega)
    rw [hidx] at hcoord
    exact (div_left_inj₀ hs0.ne').mp hcoord

private lemma injOn_affineBaseStepOne (m : ℕ) [NeZero m] :
    Set.InjOn (affineBaseStepOne m) (affineSimplexOne m) := by
  intro t ht s hs hts
  have htd : 0 < 1 - t (affineIdxLast m) := sub_pos.mpr (affineSimplex_lt_one ht.1 _)
  have hsd : 0 < 1 - s (affineIdxLast m) := sub_pos.mpr (affineSimplex_lt_one hs.1 _)
  have hlast := congrFun hts (affineIdxLast m)
  simp only [affineBaseStepOne_apply] at hlast
  have hml : t (affineIdxLast m) = s (affineIdxLast m) := by
    have h1 : t (affineIdxLast m) * (1 - s (affineIdxLast m)) =
        s (affineIdxLast m) * (1 - t (affineIdxLast m)) := by
      have := congrArg (· * ((1 - t (affineIdxLast m)) * (1 - s (affineIdxLast m)))) hlast
      field_simp at this; linarith
    linarith
  ext i
  have hi := congrFun hts i
  simp only [affineBaseStepOne_apply, hml] at hi
  exact (div_left_inj₀ hsd.ne').mp hi

private lemma injOn_affineBaseFastStep (m : ℕ) [NeZero m] (n : ℕ) :
    Set.InjOn (affineBaseFastStep m n) (affineBaseFastDomain m n) := by
  intro t ht s hs hts
  have ht0 : 0 < t 0 := affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht).1 0
  have hs0 : 0 < s 0 := affineSimplex_pos (mem_affineBaseFastDomain_iff.mp hs).1 0
  by_cases hm : 2 ≤ m
  · have hprev_lt : (⟨m - 2, by omega⟩ : Fin m).1 + 1 < m := by simp; omega
    have hidx_last : (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, hprev_lt⟩ : Fin m) =
        affineIdxLast m := Fin.ext (by simp; omega)
    have hratio : t (affineIdxLast m) / t 0 = s (affineIdxLast m) / s 0 := by
      have h := congrFun hts ⟨m - 2, by omega⟩
      rwa [affineBaseFastStep_of_lt hprev_lt, affineBaseFastStep_of_lt hprev_lt, hidx_last] at h
    have hlast := congrFun hts (affineIdxLast m)
    rw [affineBaseFastStep_last, affineBaseFastStep_last] at hlast
    have h0 : t 0 = s 0 := by
      have hrew : ∀ x : Fin m → ℝ, x 0 ≠ 0 →
          (1 - x 0 - (n : ℝ) * x (affineIdxLast m)) / x 0 =
            1 / x 0 - 1 - (n : ℝ) * (x (affineIdxLast m) / x 0) := fun x hx ↦ by
        field_simp
      rw [hrew t ht0.ne', hrew s hs0.ne', hratio] at hlast
      have hinv : 1 / t 0 = 1 / s 0 := by linarith
      have := congrArg (· * (t 0 * s 0)) hinv
      field_simp at this; linarith
    ext i
    by_cases hi : i = 0
    · subst hi; exact h0
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      let j : Fin m := ⟨i.1 - 1, by omega⟩
      have hj : j.1 + 1 < m := by simp [j]; omega
      have hcoord := congrFun hts j
      rw [affineBaseFastStep_of_lt hj, affineBaseFastStep_of_lt hj, h0] at hcoord
      have hidx : (⟨j.1 + 1, hj⟩ : Fin m) = i := Fin.ext (by simp [j]; omega)
      rw [hidx] at hcoord
      exact (div_left_inj₀ hs0.ne').mp hcoord
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    have hlast := congrFun hts 0
    rw [affineBaseFastStep_one_apply, affineBaseFastStep_one_apply] at hlast
    dsimp only at hlast
    have h0 : t 0 = s 0 := by
      have h1 : (1 - ((n : ℝ) + 1) * t 0) * s 0 = (1 - ((n : ℝ) + 1) * s 0) * t 0 := by
        have := congrArg (· * (t 0 * s 0)) hlast
        field_simp at this; linarith
      linarith
    ext i; rw [Subsingleton.elim i 0]; exact h0

private lemma measurable_affineBaseStepZero (m : ℕ) [NeZero m] :
    Measurable (affineBaseStepZero m) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseStepZero m t i) =
      fun t ↦ if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0 else (1 - t 0) / t 0 :=
    funext fun t ↦ affineBaseStepZero_apply t i
  rw [hfun]
  by_cases h : i.1 + 1 < m
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).div (measurable_pi_apply 0)
  · simp only [h, ↓reduceDIte]
    exact (measurable_const.sub (measurable_pi_apply 0)).div (measurable_pi_apply 0)

private lemma measurable_affineBaseStepOne (m : ℕ) [NeZero m] :
    Measurable (affineBaseStepOne m) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseStepOne m t i) =
      fun t ↦ t i / (1 - t (affineIdxLast m)) :=
    funext fun t ↦ affineBaseStepOne_apply t i
  rw [hfun]
  exact (measurable_pi_apply i).div (measurable_const.sub (measurable_pi_apply (affineIdxLast m)))

/-- The base affine triangle map `affineBaseTriMap m` is measurable. -/
theorem measurable_affineBaseTriMap (m : ℕ) [NeZero m] :
    Measurable (affineBaseTriMap m) := by
  have hopen : IsOpen {t : Fin m → ℝ | 1 < t 0 + t (affineIdxLast m)} :=
    isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply (affineIdxLast m)))
  rw [show affineBaseTriMap m = fun t ↦
      if 1 < t 0 + t (affineIdxLast m) then affineBaseStepZero m t else affineBaseStepOne m t from
    funext (affineBaseTriMap_def m)]
  exact Measurable.ite hopen.measurableSet
    (measurable_affineBaseStepZero m) (measurable_affineBaseStepOne m)

private lemma measurable_affineBaseFastStep (m : ℕ) [NeZero m] (n : ℕ) :
    Measurable (affineBaseFastStep m n) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseFastStep m n t i) = fun t ↦
      if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0
      else (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 :=
    funext fun t ↦ affineBaseFastStep_apply m n t i
  rw [hfun]
  by_cases h : i.1 + 1 < m
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).div (measurable_pi_apply 0)
  · simp only [h, ↓reduceDIte]
    exact ((measurable_const.sub (measurable_pi_apply 0)).sub
      (measurable_const.mul (measurable_pi_apply (affineIdxLast m)))).div (measurable_pi_apply 0)

private lemma measurable_natFloor_real : Measurable (Nat.floor : ℝ → ℕ) :=
  Nat.floor_mono.measurable

private lemma measurable_affineBaseFastIndex (m : ℕ) [NeZero m] :
    Measurable (affineBaseFastIndex m) := by
  have hfun : affineBaseFastIndex m =
      fun t ↦ ⌊(1 - t 0) / t (affineIdxLast m)⌋₊ :=
    funext fun t ↦ affineBaseFastIndex_def m t
  rw [hfun]
  exact measurable_natFloor_real.comp
    ((measurable_const.sub (measurable_pi_apply 0)).div (measurable_pi_apply (affineIdxLast m)))

/-- The base affine fast map `affineBaseFastMap m` is measurable. -/
theorem measurable_affineBaseFastMap (m : ℕ) [NeZero m] :
    Measurable (affineBaseFastMap m) := by
  have hfun : affineBaseFastMap m =
      (fun p : ℕ × (Fin m → ℝ) ↦ affineBaseFastStep m p.1 p.2) ∘
        fun t ↦ (affineBaseFastIndex m t, t) :=
    funext fun t ↦ affineBaseFastMap_def m t
  rw [hfun]
  have hpair : Measurable (fun p : ℕ × (Fin m → ℝ) ↦ affineBaseFastStep m p.1 p.2) :=
    measurable_from_prod_countable_right fun n ↦ measurable_affineBaseFastStep m n
  exact hpair.comp ((measurable_affineBaseFastIndex m).prodMk measurable_id)

private lemma volume_simplexTail_pos_and_lt_top (m : ℕ) [NeZero m] {c : ℝ}
    (hc : c < 4 / 5) :
    let U : Set (Fin m → ℝ) := {s ∈ affineSimplex m | c < s (affineIdxLast m)}
    IsOpen U ∧ 0 < volume U ∧ volume U < ⊤ := by
  intro U
  have hopen : IsOpen U :=
    isOpen_affineSimplex.inter (isOpen_lt continuous_const (continuous_apply (affineIdxLast m)))
  have hne : U.Nonempty := by
    let s : Fin m → ℝ := fun i ↦ 1 - ((i.1 : ℝ) + 1) / (5 * ((m : ℝ) + 1))
    have hden : (0 : ℝ) < 5 * ((m : ℝ) + 1) := by positivity
    refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [s, Fin.val_zero, Nat.cast_zero, zero_add]
      linarith [div_pos one_pos hden]
    · intro a b hab
      simp only [s]
      have hlt : ((a.1 : ℝ) + 1) < (b.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hab
      linarith [div_lt_div_of_pos_right hlt hden]
    · simp only [s, affineIdxLast_val]
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]; ring
      rw [hm1]
      have hle : (m : ℝ) / (5 * ((m : ℝ) + 1)) < 1 / 5 := by
        rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
      linarith
    · simp only [s, affineIdxLast_val]
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]; ring
      rw [hm1]
      have hle : (m : ℝ) / (5 * ((m : ℝ) + 1)) < 1 / 5 := by
        rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
      linarith
  have hpos : 0 < volume U := hopen.measure_pos volume hne
  have hsub : U ⊆ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1) := fun s hs i _ ↦
    ⟨affineSimplex_pos hs.1 i, affineSimplex_lt_one hs.1 i⟩
  have hfin : volume U < ⊤ := lt_of_le_of_lt (measure_mono hsub) (by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Ioo])
  exact ⟨hopen, hpos, hfin⟩

private lemma volume_preimage_le_of_jacobian_ge {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {A U : Set (Fin m → ℝ)} {C : ℝ} (hC : 0 < C) (hAm : MeasurableSet A)
    (hmaps : Set.MapsTo f A U) (hinj : Set.InjOn f A)
    (hderiv : ∀ x ∈ A, HasFDerivAt f (fderiv ℝ f x) x)
    (hjac : ∀ x ∈ A, C ≤ |(fderiv ℝ f x).det|) :
    volume A ≤ ENNReal.ofReal (1 / C) * volume U := by
  have himg : volume (f '' A) =
      ∫⁻ x in A, ENNReal.ofReal |(fderiv ℝ f x).det| := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
      (fun x hx ↦ (hderiv x hx).hasFDerivWithinAt) hinj (fun _ ↦ 1)
    simpa using h
  have hle1 : ENNReal.ofReal C * volume A ≤ volume (f '' A) := by
    rw [himg, ← setLIntegral_const]
    exact setLIntegral_mono' hAm fun x hx ↦ ENNReal.ofReal_le_ofReal (hjac x hx)
  have hle2 : ENNReal.ofReal C * volume A ≤ volume U :=
    hle1.trans (measure_mono (Set.image_subset_iff.mpr hmaps))
  calc
    volume A = (ENNReal.ofReal (1 / C) * ENNReal.ofReal C) * volume A := by
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hC.le), one_div_mul_cancel hC.ne',
        ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (1 / C) * (ENNReal.ofReal C * volume A) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (1 / C) * volume U := by gcongr

/-- Corollary 12.2 ($T$ case): there exists a measurable subset $U \subseteq \triangle_m^A$ whose
preimage under $T^A$ has strictly smaller Lebesgue measure than $U$. -/
theorem exists_measurableSet_volume_preimage_affineBaseTriMap_ne (m : ℕ) [NeZero m] :
    ∃ U : Set (Fin m → ℝ), MeasurableSet U ∧ U ⊆ affineSimplex m ∧
      volume.restrict (affineSimplex m) (affineBaseTriMap m ⁻¹' U) ≠
        volume.restrict (affineSimplex m) U := by
  let U : Set (Fin m → ℝ) := {s ∈ affineSimplex m | (1 / 2 : ℝ) < s (affineIdxLast m)}
  obtain ⟨hUopen, hUpos, hUfin⟩ := volume_simplexTail_pos_and_lt_top m (c := 1 / 2) (by norm_num)
  have hUsub : U ⊆ affineSimplex m := fun _ hs ↦ hs.1
  refine ⟨U, hUopen.measurableSet, hUsub, ?_⟩
  let A₀ : Set (Fin m → ℝ) := affineSimplexZero m ∩ affineBaseStepZero m ⁻¹' U
  let A₁ : Set (Fin m → ℝ) := affineSimplexOne m ∩ affineBaseStepOne m ⁻¹' U
  have hA₀m : MeasurableSet A₀ := isOpen_affineSimplexZero.measurableSet.inter
    (hUopen.measurableSet.preimage (measurable_affineBaseStepZero m))
  have hA₁m : MeasurableSet A₁ := isOpen_affineSimplexOne.measurableSet.inter
    (hUopen.measurableSet.preimage (measurable_affineBaseStepOne m))
  have hA₀ : volume A₀ ≤ ENNReal.ofReal (4 / 9) * volume U := by
    have h := volume_preimage_le_of_jacobian_ge (f := affineBaseStepZero m) (U := U) (C := 9 / 4)
      (by norm_num) hA₀m (fun _ hx ↦ hx.2)
      ((injOn_affineBaseStepZero m).mono Set.inter_subset_left)
      (fun t ht ↦ hasFDerivAt_affineBaseStepZero (affineSimplex_pos ht.1.1 0).ne')
      (fun t ht ↦ by
        have ht0 : 0 < t 0 := affineSimplex_pos ht.1.1 0
        have hgt : (1 / 2 : ℝ) < (1 - t 0) / t 0 := by
          have h := ht.2.2
          rw [affineBaseStepZero_last] at h
          exact h
        have ht0_lt : t 0 < 2 / 3 := by
          have := (lt_div_iff₀ ht0).mp hgt; linarith
        have hinv : (3 / 2 : ℝ) < 1 / t 0 := by
          rw [lt_div_iff₀ ht0]; linarith
        rw [abs_det_fderiv_affineBaseStepZero ht0, ← one_div_pow]
        calc
          (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by have := NeZero.pos m; omega)
          _ ≤ (1 / t 0) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hinv.le _)
    simpa [one_div_div] using h
  have hA₁ : volume A₁ ≤ ENNReal.ofReal (4 / 9) * volume U := by
    have h := volume_preimage_le_of_jacobian_ge (f := affineBaseStepOne m) (U := U) (C := 9 / 4)
      (by norm_num) hA₁m (fun _ hx ↦ hx.2)
      ((injOn_affineBaseStepOne m).mono Set.inter_subset_left)
      (fun t ht ↦ hasFDerivAt_affineBaseStepOne (sub_pos.mpr (affineSimplex_lt_one ht.1.1 _)).ne')
      (fun t ht ↦ by
        have hd : 0 < 1 - t (affineIdxLast m) := sub_pos.mpr (affineSimplex_lt_one ht.1.1 _)
        have hgt : (1 / 2 : ℝ) < t (affineIdxLast m) / (1 - t (affineIdxLast m)) := by
          simpa [affineBaseStepOne_apply] using ht.2.2
        have hd_lt : 1 - t (affineIdxLast m) < 2 / 3 := by
          have := (lt_div_iff₀ hd).mp hgt; linarith
        have hinv : (3 / 2 : ℝ) < 1 / (1 - t (affineIdxLast m)) := by
          rw [lt_div_iff₀ hd]; linarith
        rw [abs_det_fderiv_affineBaseStepOne (affineSimplex_lt_one ht.1.1 _), ← one_div_pow]
        calc
          (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by have := NeZero.pos m; omega)
          _ ≤ (1 / (1 - t (affineIdxLast m))) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hinv.le _)
    simpa [one_div_div] using h
  have hcover : affineBaseTriMap m ⁻¹' U ∩ affineSimplex m ⊆
      A₀ ∪ A₁ ∪ affineSimplexDiag m := by
    intro t ⟨hU, ht⟩
    have hpart := ht
    rw [← affineSimplexZero_union_affineSimplexOne_union_affineSimplexDiag (m := m)] at hpart
    rcases hpart with (hz | ho) | hd
    · left; left
      exact ⟨hz, by rwa [Set.mem_preimage, ← affineBaseTriMap_eq_affineBaseStepZero_of_mem hz]⟩
    · left; right
      exact ⟨ho, by rwa [Set.mem_preimage, ← affineBaseTriMap_eq_affineBaseStepOne_of_mem ho]⟩
    · right; exact hd
  have hlt : volume.restrict (affineSimplex m) (affineBaseTriMap m ⁻¹' U) <
      volume.restrict (affineSimplex m) U := by
    rw [Measure.restrict_apply (hUopen.measurableSet.preimage (measurable_affineBaseTriMap m)),
      Measure.restrict_apply hUopen.measurableSet, Set.inter_eq_left.mpr hUsub]
    calc
      volume (affineBaseTriMap m ⁻¹' U ∩ affineSimplex m)
        ≤ volume (A₀ ∪ A₁ ∪ affineSimplexDiag m) := measure_mono hcover
      _ ≤ volume (A₀ ∪ A₁) + volume (affineSimplexDiag m) := measure_union_le _ _
      _ = volume (A₀ ∪ A₁) := by rw [volume_affineSimplexDiag_eq_zero m, add_zero]
      _ ≤ volume A₀ + volume A₁ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (4 / 9) * volume U + ENNReal.ofReal (4 / 9) * volume U :=
          add_le_add hA₀ hA₁
      _ = ENNReal.ofReal (8 / 9) * volume U := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < 1 * volume U := by
          refine ENNReal.mul_lt_mul_left hUpos.ne' hUfin.ne ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
      _ = volume U := one_mul _
  exact hlt.ne

/-- Corollary 12.2 ($T$ case): Lebesgue measure on $\triangle_m^A$ is not invariant under
$T^A$. -/
theorem not_measurePreserving_volume_affineBaseTriMap (m : ℕ) [NeZero m] :
    ¬ MeasurePreserving (affineBaseTriMap m)
      (volume.restrict (affineSimplex m)) (volume.restrict (affineSimplex m)) := by
  intro hmp
  obtain ⟨U, hUm, _, hne⟩ := exists_measurableSet_volume_preimage_affineBaseTriMap_ne m
  exact hne (hmp.measure_preimage hUm.nullMeasurableSet)

private lemma tsum_inv_sq_shift_le :
    (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 7 / 4) ^ 2)) ≤ ENNReal.ofReal (44 / 49) := by
  refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  cases K with
  | zero => simp; norm_num
  | succ K =>
      rw [Finset.sum_range_succ']
      have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, 1 / (((k + 1 : ℕ) : ℝ) + 7 / 4) ^ 2 ≤
          4 / 7 - 1 / ((N : ℝ) + 7 / 4) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ]
            have hstep : 1 / (((N + 1 : ℕ) : ℝ) + 7 / 4) ^ 2 ≤
                1 / ((N : ℝ) + 7 / 4) - 1 / (((N + 1 : ℕ) : ℝ) + 7 / 4) := by
              have h1 : (0 : ℝ) < (N : ℝ) + 7 / 4 := by positivity
              have h2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 7 / 4 := by positivity
              have hdiff : 1 / ((N : ℝ) + 7 / 4) - 1 / (((N + 1 : ℕ) : ℝ) + 7 / 4) =
                  1 / (((N : ℝ) + 7 / 4) * (((N + 1 : ℕ) : ℝ) + 7 / 4)) := by
                push_cast; field_simp; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (by push_cast; linarith) h2.le
            linarith
      have hK := htele K
      have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 7 / 4) := by positivity
      simp only [Nat.cast_zero, zero_add]
      linarith

private lemma tsum_inv_cube_shift_le :
    (∑' n : ℕ, ENNReal.ofReal (1 / (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3)) ≤
      ENNReal.ofReal (640 / 1029) := by
  refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  cases K with
  | zero => simp; norm_num
  | succ K =>
      rw [Finset.sum_range_succ']
      have htele : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, 1 / (7 / 4 + (3 / 4) * ((k + 1 : ℕ) : ℝ)) ^ 3 ≤
            (16 / 21 : ℝ) * (4 / 7 - 1 / (7 / 4 + (3 / 4) * (N : ℝ))) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ]
            let a : ℝ := 7 / 4 + (3 / 4) * (N : ℝ)
            let b : ℝ := 7 / 4 + (3 / 4) * ((N + 1 : ℕ) : ℝ)
            have ha : 0 < a := by dsimp [a]; positivity
            have hb : 0 < b := by dsimp [b]; positivity
            have hba : b - a = 3 / 4 := by dsimp [a, b]; push_cast; ring
            have hstep : 1 / b ^ 3 ≤ (16 / 21 : ℝ) * (1 / a - 1 / b) := by
              have hdiff : (16 / 21 : ℝ) * (1 / a - 1 / b) = (4 / 7 : ℝ) / (a * b) := by
                have : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
                rw [this, hba]; ring
              rw [hdiff, div_le_div_iff₀ (pow_pos hb 3) (mul_pos ha hb)]
              have ha_le : a ≤ b := by linarith
              have hb_ge : (7 / 4 : ℝ) ≤ b := by
                dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
              nlinarith [mul_le_mul_of_nonneg_right ha_le hb.le]
            change _ + 1 / b ^ 3 ≤ (16 / 21 : ℝ) * (4 / 7 - 1 / b)
            change _ ≤ (16 / 21 : ℝ) * (4 / 7 - 1 / a) at ih
            linarith
      have hK := htele K
      have hpos : (0 : ℝ) < 1 / (7 / 4 + (3 / 4) * (K : ℝ)) := by positivity
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith

/-- Corollary 12.2 ($G$ case): there exists a measurable subset $U \subseteq \triangle_m^A$ whose
preimage under $G^A$ has strictly smaller Lebesgue measure than $U$. -/
theorem exists_measurableSet_volume_preimage_affineBaseFastMap_ne (m : ℕ) [NeZero m] :
    ∃ U : Set (Fin m → ℝ), MeasurableSet U ∧ U ⊆ affineSimplex m ∧
      volume.restrict (affineSimplex m) (affineBaseFastMap m ⁻¹' U) ≠
        volume.restrict (affineSimplex m) U := by
  let U : Set (Fin m → ℝ) := {s ∈ affineSimplex m | (3 / 4 : ℝ) < s (affineIdxLast m)}
  obtain ⟨hUopen, hUpos, hUfin⟩ := volume_simplexTail_pos_and_lt_top m (c := 3 / 4) (by norm_num)
  have hUsub : U ⊆ affineSimplex m := fun _ hs ↦ hs.1
  refine ⟨U, hUopen.measurableSet, hUsub, ?_⟩
  let A : ℕ → Set (Fin m → ℝ) := fun n ↦ affineBaseFastDomain m n ∩ affineBaseFastStep m n ⁻¹' U
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    (isOpen_affineBaseFastDomain n).measurableSet.inter
      (hUopen.measurableSet.preimage (measurable_affineBaseFastStep m n))
  have hcover : affineBaseFastMap m ⁻¹' U ∩ affineSimplex m ⊆
      (⋃ n, A n) ∪ (affineSimplex m \ ⋃ n, affineBaseFastDomain m n) := by
    intro t ⟨hU, ht⟩
    by_cases hmem : t ∈ ⋃ n, affineBaseFastDomain m n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      left; exact Set.mem_iUnion.mpr
        ⟨n, hn, by rwa [Set.mem_preimage, ← affineBaseFastMap_eq_step_of_mem hn]⟩
    · right; exact ⟨ht, hmem⟩
  have hsum_le : volume.restrict (affineSimplex m) (affineBaseFastMap m ⁻¹' U) ≤
      ∑' n, volume (A n) := by
    rw [Measure.restrict_apply (hUopen.measurableSet.preimage (measurable_affineBaseFastMap m))]
    calc
      volume (affineBaseFastMap m ⁻¹' U ∩ affineSimplex m)
        ≤ volume ((⋃ n, A n) ∪ (affineSimplex m \ ⋃ n, affineBaseFastDomain m n)) :=
          measure_mono hcover
      _ ≤ volume (⋃ n, A n) + volume (affineSimplex m \ ⋃ n, affineBaseFastDomain m n) :=
          measure_union_le _ _
      _ = volume (⋃ n, A n) := by
          rw [volume_affineSimplex_diff_iUnion_fastDomain_eq_zero m, add_zero]
      _ ≤ ∑' n, volume (A n) := measure_iUnion_le _
  have hlt : volume.restrict (affineSimplex m) (affineBaseFastMap m ⁻¹' U) <
      volume.restrict (affineSimplex m) U := by
    rw [Measure.restrict_apply hUopen.measurableSet, Set.inter_eq_left.mpr hUsub]
    by_cases hm : 2 ≤ m
    · have hAn : ∀ n : ℕ, volume (A n) ≤
          ENNReal.ofReal (1 / (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3) * volume U := fun n ↦
        volume_preimage_le_of_jacobian_ge (f := affineBaseFastStep m n)
          (C := (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3) (by positivity)
          (hAm n) (fun _ hx ↦ hx.2) ((injOn_affineBaseFastStep m n).mono Set.inter_subset_left)
          (fun t ht ↦ hasFDerivAt_affineBaseFastStep n
            (affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht.1).1 0).ne')
          (fun t ht ↦ by
            have ht0 : 0 < t 0 := affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht.1).1 0
            have hlast : (3 / 4 : ℝ) < (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 := by
              have h := ht.2.2
              rw [affineBaseFastStep_last] at h
              exact h
            have hprev_lt : (⟨m - 2, by omega⟩ : Fin m).1 + 1 < m := by simp; omega
            have hprev_idx : (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, hprev_lt⟩ : Fin m) =
                affineIdxLast m := Fin.ext (by simp; omega)
            have hprev_lt_last : (⟨m - 2, by omega⟩ : Fin m) < affineIdxLast m := by
              change m - 2 < m - 1; omega
            have hratio : (3 / 4 : ℝ) < t (affineIdxLast m) / t 0 := by
              have hst := ht.2.1.2.1 hprev_lt_last
              rw [affineBaseFastStep_of_lt hprev_lt, hprev_idx] at hst
              exact lt_trans ht.2.2 hst
            have htlast : (3 / 4 : ℝ) * t 0 < t (affineIdxLast m) := (lt_div_iff₀ ht0).mp hratio
            have h1 : (3 / 4 : ℝ) * t 0 < 1 - t 0 - (n : ℝ) * t (affineIdxLast m) :=
              (lt_div_iff₀ ht0).mp hlast
            have hinv : 7 / 4 + (3 / 4) * (n : ℝ) ≤ 1 / t 0 := by
              rw [le_div_iff₀ ht0]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
            rw [abs_det_fderiv_affineBaseFastStep n ht0, ← one_div_pow]
            calc
              (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3
                ≤ (7 / 4 + (3 / 4) * (n : ℝ)) ^ (m + 1) :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
              _ ≤ (1 / t 0) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hinv _)
      calc
        volume.restrict (affineSimplex m) (affineBaseFastMap m ⁻¹' U)
          ≤ ∑' n : ℕ, volume (A n) := hsum_le
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3) * volume U :=
            tsum_le_tsum hAn
        _ = (∑' n : ℕ, ENNReal.ofReal (1 / (7 / 4 + (3 / 4) * (n : ℝ)) ^ 3)) * volume U :=
            ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (640 / 1029) * volume U := by
            gcongr; exact tsum_inv_cube_shift_le
        _ < 1 * volume U := by
            refine ENNReal.mul_lt_mul_left hUpos.ne' hUfin.ne ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
        _ = volume U := one_mul _
    · have hm1 : m = 1 := by have := NeZero.pos m; omega
      subst hm1
      have hAn : ∀ n : ℕ, volume (A n) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 7 / 4) ^ 2) * volume U := fun n ↦
        volume_preimage_le_of_jacobian_ge (f := affineBaseFastStep 1 n)
          (C := ((n : ℝ) + 7 / 4) ^ 2) (by positivity)
          (hAm n) (fun _ hx ↦ hx.2) ((injOn_affineBaseFastStep 1 n).mono Set.inter_subset_left)
          (fun t ht ↦ hasFDerivAt_affineBaseFastStep n
            (affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht.1).1 0).ne')
          (fun t ht ↦ by
            have ht0 : 0 < t 0 := affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht.1).1 0
            have hgt : (3 / 4 : ℝ) < (1 - ((n : ℝ) + 1) * t 0) / t 0 := by
              have h := ht.2.2
              rw [affineIdxLast_one, affineBaseFastStep_one_apply] at h; exact h
            have hinv : (n : ℝ) + 7 / 4 ≤ 1 / t 0 := by
              rw [le_div_iff₀ ht0]; linarith [(lt_div_iff₀ ht0).mp hgt]
            rw [abs_det_fderiv_affineBaseFastStep n ht0, ← one_div_pow]
            exact pow_le_pow_left₀ (by positivity) hinv 2)
      calc
        volume.restrict (affineSimplex 1) (affineBaseFastMap 1 ⁻¹' U)
          ≤ ∑' n : ℕ, volume (A n) := hsum_le
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 7 / 4) ^ 2) * volume U :=
            tsum_le_tsum hAn
        _ = (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 7 / 4) ^ 2)) * volume U :=
            ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (44 / 49) * volume U := by
            gcongr; exact tsum_inv_sq_shift_le
        _ < 1 * volume U := by
            refine ENNReal.mul_lt_mul_left hUpos.ne' hUfin.ne ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
        _ = volume U := one_mul _
  exact hlt.ne

/-- Corollary 12.2 ($G$ case): Lebesgue measure on $\triangle_m^A$ is not invariant under
$G^A$. -/
theorem not_measurePreserving_volume_affineBaseFastMap (m : ℕ) [NeZero m] :
    ¬ MeasurePreserving (affineBaseFastMap m)
      (volume.restrict (affineSimplex m)) (volume.restrict (affineSimplex m)) := by
  intro hmp
  obtain ⟨U, hUm, _, hne⟩ := exists_measurableSet_volume_preimage_affineBaseFastMap_ne m
  exact hne (hmp.measure_preimage hUm.nullMeasurableSet)

end NonInvariance

end Papers.arxiv_2606_28014
