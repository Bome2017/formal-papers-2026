module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.LocalCokernelCalculations

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded-Dimension Local Ideal-Haar Cokernel Probabilities (Part 1: `1 × 1`, `1 × 2`, `2 × 3`)

This module formalizes the bounded-dimension (`1 × 1`, `1 × 2`, `2 × 3`) local ideal-Haar cokernel
isomorphism probability evaluations in Section 4.3 and Appendix B.2 of Nikita Lvov and Alexander
Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms. (The `1 × 1` discriminant ideal-Haar
probabilities of Section 4.4 live in `Papers/arxiv-2603.26932/LocalIdealHaarProbs.lean`.)

## Main declarations

* `symMatrixVec_one_subsingleton_prob`, `rectMatrixVec_one_subsingleton_prob`: probability
  `1 - 1 / q` that `matrixVecCoker K z` is trivial for `1 × 1` `K` over `𝔪` and `z` over `𝒪`
  (`eq:TrustyOak`).
* `quot_ideal_iso_fq_iff`, `idealPair_span_eq_maximal_prob`, `matrixVecCokerOneEquiv`:
  characterization of ideals `J` with `𝒪 ⧸ J ≃ₗ[ℤ[X]] 𝔽_q`, generating-pair probability
  `(1 - 1 / q^2)(1 - 1 / q)` (`eq:DizzyCrow`), and `1 × 2` cokernel identification.
* `symMatrixVec_one_iso_fq_prob`, `rectMatrixVec_one_iso_fq_prob`: `1 × 2` symmetric and
  rectangular ideal-Haar probabilities `(1 / q)(1 - 1 / q^2)(1 - 1 / q)` (`eq:DizzyCrow`,
  `eq:DizzyCrow2`).
* `symMatrixVec_two_iso_fq_prob`, `rectMatrixVec_two_iso_fq_prob`: `2 × 3` symmetric and
  rectangular ideal-Haar probabilities `(1 - 1 / q^2)^2(1 - 1 / q)` (`eq:ZenCity`,
  `eq:OccultDew2`).

## Source correspondence

* Section 4.3 (`eq:TrustyOak`, `eq:DizzyCrow`, `eq:ZenCity`): `symMatrixVec_one_subsingleton_prob`,
  `symMatrixVec_one_iso_fq_prob`, `symMatrixVec_two_iso_fq_prob`.
* Appendix B.2 (`eq:DizzyCrow2`, `eq:OccultDew2`): `rectMatrixVec_one_subsingleton_prob`,
  `rectMatrixVec_one_iso_fq_prob`, `rectMatrixVec_two_iso_fq_prob`.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory
open scoped ENNReal Topology Pointwise

section BoundedDimWalkProbs

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "𝔽" => IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

/-! ### `1 × 1` and `1 × 2` ideal-Haar probabilities (`eq:TrustyOak`, `eq:DizzyCrow`) -/

private lemma matrixVecCoker_one_subsingleton_iff (X : Matrix (Fin 1) (Fin 1) ↥𝔪)
    (z : Fin 1 → 𝒪) :
    Subsingleton (matrixVecCoker (X.map Subtype.val) z) ↔ z 0 ∉ 𝔪 := by
  rw [subsingleton_matrixCoker_iff_residue_rank, ← subsingleton_matrixCoker_field_iff]
  have hres0 : IsLocalRing.residue 𝒪 (X 0 0).1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (X 0 0).2
  let A𝔽 := (concatCols (X.map Subtype.val) (vecToCol z)).map (IsLocalRing.residue 𝒪)
  have hrange : LinearMap.range A𝔽.mulVecLin =
      Submodule.span 𝔽 {fun _ : Fin 1 ↦ IsLocalRing.residue 𝒪 (z 0)} := by
    have hmap : A𝔽 = concatCols 0 (vecToCol fun i ↦ IsLocalRing.residue 𝒪 (z i)) := by
      ext i j; fin_cases i
      simp only [A𝔽, Matrix.map_apply, concatCols_apply]
      rcases finSumFinEquiv.symm j with j₁ | j₂
      · fin_cases j₁; simp [hres0]
      · fin_cases j₂; simp
    rw [hmap, range_mulVecLin_concatCols, range_mulVecLin_vecToCol,
      show LinearMap.range (0 : Matrix (Fin 1) (Fin 1) 𝔽).mulVecLin = ⊥ by ext v; simp, bot_sup_eq,
      show (fun i : Fin 1 ↦ IsLocalRing.residue 𝒪 (z i)) =
        fun _ : Fin 1 ↦ IsLocalRing.residue 𝒪 (z 0) by ext i; fin_cases i; rfl]
  rw [Submodule.Quotient.subsingleton_iff, hrange]
  refine ⟨fun htop hz_mem ↦ ?_, fun hz_not ↦ top_unique fun w _ ↦ ?_⟩
  · have hz0 : IsLocalRing.residue 𝒪 (z 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz_mem
    have hbot : Submodule.span 𝔽 {fun _ : Fin 1 ↦ IsLocalRing.residue 𝒪 (z 0)} = ⊥ := by
      rw [hz0]; exact Submodule.span_zero_singleton 𝔽
    have h1 : (fun _ : Fin 1 ↦ (1 : 𝔽)) ∈ (⊥ : Submodule 𝔽 (Fin 1 → 𝔽)) :=
      hbot ▸ htop ▸ Submodule.mem_top
    exact one_ne_zero (congr_fun ((Submodule.mem_bot 𝔽).mp h1) 0)
  · have hz_ne : IsLocalRing.residue 𝒪 (z 0) ≠ 0 := fun h0 ↦
      hz_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    rw [Submodule.mem_span_singleton]
    exact ⟨w 0 * (IsLocalRing.residue 𝒪 (z 0))⁻¹, by ext i; fin_cases i; simp [hz_ne]⟩

private lemma vecMeasure_one_notMem_maximal :
    (vecMeasure (ringHaar 𝒪) 1).real { z : Fin 1 → 𝒪 | z 0 ∉ 𝔪 } =
      1 - 1 / ((p : ℝ) ^ β.natDegree) := by
  have hpi : { z : Fin 1 → 𝒪 | z 0 ∉ 𝔪 } = Set.univ.pi (fun _ : Fin 1 ↦ { x : 𝒪 | x ∉ 𝔪 }) := by
    ext z; simp
  rw [Measure.real, vecMeasure_def, hpi, Measure.pi_pi,
    Finset.prod_unique_nonempty _ _ ⟨0, by simp⟩,
    ← Measure.real_def, ringHaar_real_notMem_maximalIdeal]

/-- `k = 1` trivial symmetric vector-cokernel probability `1 - 1 / q` (`eq:TrustyOak`,
`main.tex` line 1049). -/
theorem symMatrixVec_one_subsingleton_prob :
    ((symMatrixMeasure (idealHaar 𝔪) 1).prod (vecMeasure (ringHaar 𝒪) 1)).real
      { Kz | Subsingleton (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2) } =
      1 - 1 / ((p : ℝ) ^ β.natDegree) := by
  have hset : { Kz : SymMatrix ↥𝔪 1 × (Fin 1 → 𝒪) |
      Subsingleton (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2) } =
      Set.univ ×ˢ { z : Fin 1 → 𝒪 | z 0 ∉ 𝔪 } := by
    ext ⟨K, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
    exact matrixVecCoker_one_subsingleton_iff p β hβ hirr K.1 z
  rw [hset, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def,
    vecMeasure_one_notMem_maximal]

/-- `k = 1` trivial rectangular vector-cokernel probability `1 - 1 / q` (Appendix B.2). -/
theorem rectMatrixVec_one_subsingleton_prob :
    ((rectMatrixMeasure (idealHaar 𝔪) 1 1).prod (vecMeasure (ringHaar 𝒪) 1)).real
      { Kz | Subsingleton (matrixVecCoker (Kz.1.map Subtype.val) Kz.2) } =
      1 - 1 / ((p : ℝ) ^ β.natDegree) := by
  have hset : { Kz : Matrix (Fin 1) (Fin 1) ↥𝔪 × (Fin 1 → 𝒪) |
      Subsingleton (matrixVecCoker (Kz.1.map Subtype.val) Kz.2) } =
      Set.univ ×ˢ { z : Fin 1 → 𝒪 | z 0 ∉ 𝔪 } := by
    ext ⟨K, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
    exact matrixVecCoker_one_subsingleton_iff p β hβ hirr K z
  rw [hset, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def,
    vecMeasure_one_notMem_maximal]

/-- For any ideal `J` of `𝒪`, `(𝒪 ⧸ J) ≃ₗ[ℤ[X]] 𝔽_q` holds iff `J = 𝔪`. -/
theorem quot_ideal_iso_fq_iff (J : Ideal 𝒪) :
    Nonempty ((𝒪 ⧸ J) ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔ J = 𝔪 := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  refine ⟨fun ⟨e⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨(residueFieldAlgEquivPolyZModQuot p hirr).toLinearEquiv⟩⟩
  have hcard_fq : Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) = p ^ β.natDegree := by
    simpa [pow_one] using natCard_polyZModQuot_pow p β hβ 1
  have hcard_J : Nat.card (𝒪 ⧸ J) = p ^ β.natDegree := (Nat.card_congr e.toEquiv).trans hcard_fq
  have hgt1 : 1 < p ^ β.natDegree :=
    one_lt_pow₀ (Fact.out : p.Prime).one_lt
      (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible_mod p hβ hirr))
  have hJ_ne_top : J ≠ ⊤ := by
    rintro rfl
    have h1 : Nat.card (𝒪 ⧸ (⊤ : Ideal 𝒪)) = 1 := Nat.card_unique
    omega
  have hJ : J ≤ 𝔪 := IsLocalRing.le_maximalIdeal hJ_ne_top
  refine le_antisymm hJ ?_
  have hcard_m : Nat.card (𝒪 ⧸ 𝔪) = p ^ β.natDegree :=
    natCard_residueField_localPieceRingBorel p β hβ hirr
  have hp_ne : p ^ β.natDegree ≠ 0 := by omega
  let _ : Fintype (𝒪 ⧸ J) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (hcard_J ▸ hp_ne))
  let _ : Fintype (𝒪 ⧸ 𝔪) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (hcard_m ▸ hp_ne))
  have hbij : Function.Bijective (Ideal.Quotient.factor hJ) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨Ideal.Quotient.factor_surjective hJ, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_J, hcard_m]⟩
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (hbij.injective ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm))

/-- Two elements `k₁, k₂ ∈ 𝔪` generate `𝔪` iff their images span the `𝔽_q`-cotangent space. -/
theorem ideal_pair_span_eq_maximal_iff_cotangent (k₁ k₂ : ↥𝔪) :
    Ideal.span {k₁.1, k₂.1} = 𝔪 ↔
      Submodule.span 𝔽 {cotangentCoordAddHom p β hβ hirr k₁,
        cotangentCoordAddHom p β hβ hirr k₂} = ⊤ := by
  let S : Submodule 𝒪 ↥𝔪 := Submodule.span 𝒪 {k₁, k₂}
  have hS_top : Ideal.span {k₁.1, k₂.1} = 𝔪 ↔ S = ⊤ := by
    refine ⟨fun heq ↦ top_unique fun x _ ↦ ?_, fun htop ↦ le_antisymm ?_ fun x hx ↦ ?_⟩
    · have hx : x.1 ∈ Ideal.span {k₁.1, k₂.1} := heq.symm ▸ x.2
      rw [Ideal.mem_span_pair] at hx
      obtain ⟨r₁, r₂, hab⟩ := hx
      have hxeq : x = r₁ • k₁ + r₂ • k₂ := Subtype.ext hab.symm
      rw [hxeq]
      exact add_mem (Submodule.smul_mem _ r₁ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ r₂ (Submodule.subset_span (by simp)))
    · rw [Ideal.span_le]; intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact k₁.2
      · exact Set.mem_singleton_iff.mp hy ▸ k₂.2
    · have hxS : (⟨x, hx⟩ : ↥𝔪) ∈ S := htop ▸ Submodule.mem_top
      have : ∀ y ∈ S, y.1 ∈ Ideal.span {k₁.1, k₂.1} := fun y hy ↦ by
        refine Submodule.span_induction (fun z hz ↦ ?_) (zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
          (fun r _ _ h ↦ Ideal.mul_mem_left (Ideal.span {k₁.1, k₂.1}) r h) hy
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff.mp hz]; exact Ideal.subset_span (by simp)
      exact this ⟨x, hx⟩ hxS
  rw [hS_top]
  let π : ↥𝔪 →ₗ[𝒪] (Fin 2 → 𝔽) :=
    ((cotangentEquivResidueFin2 p β hβ hirr).toLinearMap.restrictScalars 𝒪).comp
      (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)))
  have hπ_eq : ∀ k : ↥𝔪, cotangentCoordAddHom p β hβ hirr k = π k := fun k ↦
    cotangentCoordAddHom_apply p β hβ hirr k
  have hspan_𝔽 : ∀ w : Fin 2 → 𝔽,
      w ∈ Submodule.span 𝔽 {cotangentCoordAddHom p β hβ hirr k₁,
        cotangentCoordAddHom p β hβ hirr k₂} ↔
      ∃ r₁ r₂ : 𝒪, r₁ • π k₁ + r₂ • π k₂ = w := fun w ↦ by
    rw [hπ_eq k₁, hπ_eq k₂, Submodule.mem_span_pair]
    refine ⟨fun ⟨c₁, c₂, hc⟩ ↦ ?_, fun ⟨r₁, r₂, hr⟩ ↦
      ⟨IsLocalRing.residue 𝒪 r₁, IsLocalRing.residue 𝒪 r₂, hr⟩⟩
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    exact ⟨r₁, r₂, hc⟩
  refine ⟨fun htop ↦ top_unique fun w _ ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := surjective_cotangentCoordAddHom p β hβ hirr w
    obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : k ∈ S)
    exact (hspan_𝔽 _).mpr ⟨r₁, r₂, by rw [← map_smul, ← map_smul, ← map_add, hπ_eq]⟩
  · have hQ_le : (⊤ : Submodule 𝒪 (↥𝔪 ⧸ S)) ≤ 𝔪 • (⊤ : Submodule 𝒪 (↥𝔪 ⧸ S)) := by
      rintro q -
      obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective S q
      obtain ⟨r₁, r₂, hr⟩ := (hspan_𝔽 (π k)).mp (htop ▸ Submodule.mem_top)
      have hker : k - (r₁ • k₁ + r₂ • k₂) ∈ 𝔪 • (⊤ : Submodule 𝒪 ↥𝔪) := by
        rw [← Submodule.ker_mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)), LinearMap.mem_ker]
        apply (cotangentEquivResidueFin2 p β hβ hirr).injective
        rw [map_zero, map_sub, map_sub]
        have hπ_sub : cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ k) -
            cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ (r₁ • k₁ + r₂ • k₂)) =
            π k - (r₁ • π k₁ + r₂ • π k₂) := by
          change π k - π (r₁ • k₁ + r₂ • k₂) = π k - (r₁ • π k₁ + r₂ • π k₂)
          rw [map_add, map_smul, map_smul]
        rw [hπ_sub]; exact sub_eq_zero.mpr hr.symm
      have hS0 : Submodule.mkQ S (r₁ • k₁ + r₂ • k₂) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact add_mem (Submodule.smul_mem _ r₁ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ r₂ (Submodule.subset_span (by simp)))
      rw [show Submodule.mkQ S k = Submodule.mkQ S (k - (r₁ • k₁ + r₂ • k₂)) by
        rw [map_sub, hS0, sub_zero]]
      refine Submodule.smul_induction_on hker (fun m hm z _ ↦ ?_)
        (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      rw [LinearMap.map_smul]; exact Submodule.smul_mem_smul hm Submodule.mem_top
    have : IsNoetherian 𝒪 ↥𝔪 := isNoetherian_of_isNoetherianRing_of_finite 𝒪 ↥𝔪
    have : Module.Finite 𝒪 ↥𝔪 := Module.IsNoetherian.finite 𝒪 ↥𝔪
    have : Module.Finite 𝒪 (↥𝔪 ⧸ S) :=
      Module.Finite.of_surjective (Submodule.mkQ S) (Submodule.mkQ_surjective S)
    have hbot : (⊤ : Submodule 𝒪 (↥𝔪 ⧸ S)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 ⊤
        Module.Finite.fg_top hQ_le maximalIdeal_le_jacobson_local
    refine top_unique fun k _ ↦ ?_
    have hk0 : Submodule.mkQ S k = 0 := (Submodule.mem_bot 𝒪).mp (hbot ▸ Submodule.mem_top)
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hk0

/-- Two vectors `u, v : Fin 2 → K` span `Fin 2 → K` iff `u ≠ 0` and `v ∉ K ∙ u`. -/
theorem span_pair_fin2_eq_top_iff {K : Type*} [Field K] (u v : Fin 2 → K) :
    Submodule.span K {u, v} = ⊤ ↔ u ≠ 0 ∧ v ∉ Submodule.span K {u} := by
  have h2 : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  refine ⟨fun htop ↦ ⟨?_, ?_⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  · rintro rfl
    have hsp : Submodule.span K {(0 : Fin 2 → K), v} = Submodule.span K {v} := by simp
    have h1 : Module.finrank K ↥(Submodule.span K {v}) ≤ 1 := by
      by_cases hv0 : v = 0
      · rw [hv0, Submodule.span_zero_singleton]; simp
      · rw [finrank_span_singleton hv0]
    have htop2 : Module.finrank K ↥(⊤ : Submodule K (Fin 2 → K)) = 2 := by rw [finrank_top, h2]
    rw [← htop, hsp] at htop2; omega
  · intro hv_mem
    have hsp : Submodule.span K {u, v} ≤ Submodule.span K {u} := by
      rw [Submodule.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact Submodule.subset_span (Set.mem_singleton x)
      · exact Set.mem_singleton_iff.mp hx ▸ hv_mem
    have hu0 : u ≠ 0 := by
      rintro rfl; simp only [Submodule.span_zero_singleton] at hsp
      have htop0 := le_bot_iff.mp (htop ▸ hsp)
      have h1 : (fun _ : Fin 2 ↦ (1 : K)) ∈ (⊥ : Submodule K (Fin 2 → K)) :=
        htop0 ▸ Submodule.mem_top
      exact one_ne_zero (congr_fun ((Submodule.mem_bot K).mp h1) 0)
    have hle := Submodule.finrank_mono hsp
    rw [htop, finrank_top, h2, finrank_span_singleton hu0] at hle; omega
  · have hlt : Submodule.span K {u} < Submodule.span K {u, v} :=
      lt_of_le_of_ne (Submodule.span_mono (by simp)) fun heq ↦
        hv (heq ▸ Submodule.subset_span (by simp))
    have hfl := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton hu] at hfl
    exact Submodule.eq_top_of_finrank_eq (by
      have hle := Submodule.finrank_le (Submodule.span K {u, v})
      rw [h2] at hle; omega)

private lemma card_spanning_pairs_fin2 {K : Type*} [Field K] [Fintype K] :
    (Finset.univ.filter (fun uv : (Fin 2 → K) × (Fin 2 → K) ↦
      Submodule.span K {uv.1, uv.2} = ⊤)).card =
      ((Fintype.card K) ^ 2 - 1) * ((Fintype.card K) ^ 2 - Fintype.card K) := by
  classical
  let U : Finset (Fin 2 → K) := Finset.univ.erase 0
  let V (u : Fin 2 → K) : Finset (Fin 2 → K) :=
    Finset.univ.filter (fun v ↦ v ∉ Submodule.span K {u})
  have hmap : Finset.univ.filter (fun uv : (Fin 2 → K) × (Fin 2 → K) ↦
      Submodule.span K {uv.1, uv.2} = ⊤) =
      (U.sigma V).map ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        injection h with h₁ h₂; subst h₁ h₂; rfl⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, span_pair_fin2_eq_top_iff,
      Finset.mem_map, Finset.mem_sigma, U, V, Finset.mem_erase, ne_eq]
    refine ⟨fun ⟨hu, hv⟩ ↦ ⟨⟨u, v⟩, ⟨⟨hu, trivial⟩, hv⟩, rfl⟩, ?_⟩
    rintro ⟨⟨u', v'⟩, ⟨⟨hu', _⟩, hv'⟩, h⟩
    injection h with h₁ h₂; subst h₁ h₂; exact ⟨hu', hv'⟩
  have hcard2 : Fintype.card (Fin 2 → K) = (Fintype.card K) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hV_card : ∀ u ∈ U, (V u).card = (Fintype.card K) ^ 2 - Fintype.card K := fun u hu ↦ by
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2 → K)))
      (p := fun v ↦ v ∈ Submodule.span K {u})
    have hsp_card : (Finset.univ.filter (fun v : Fin 2 → K ↦ v ∈ Submodule.span K {u})).card =
        Fintype.card K := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
        finrank_span_singleton hu0, pow_one]
    change _ + (V u).card = Finset.univ.card at hadd
    rw [hsp_card, Finset.card_univ, hcard2] at hadd; omega
  rw [hmap, Finset.card_map, Finset.card_sigma, Finset.sum_congr rfl hV_card, Finset.sum_const,
    smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard2]

/-- Probability `(1 - 1 / q^2) * (1 - 1 / q)` that two independent `idealHaar 𝔪` elements generate
`𝔪` (`eq:DizzyCrow`, `main.tex` line 1086). -/
theorem idealPair_span_eq_maximal_prob :
    ((idealHaar 𝔪).prod (idealHaar 𝔪)).real
      { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } =
      (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) * (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  classical
  let _ : Fintype 𝔽 :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [natCard_residueField_localPieceRingBorel]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let f := cotangentCoordAddHom p β hβ hirr
  let SF : Finset ((Fin 2 → 𝔽) × (Fin 2 → 𝔽)) :=
    Finset.univ.filter (fun uv ↦ Submodule.span 𝔽 {uv.1, uv.2} = ⊤)
  let box (uv : (Fin 2 → 𝔽) × (Fin 2 → 𝔽)) : Set (↥𝔪 × ↥𝔪) := (f ⁻¹' {uv.1}) ×ˢ (f ⁻¹' {uv.2})
  have hset : { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } = ⋃ uv ∈ SF, box uv := by
    ext ⟨k₁, k₂⟩
    simp only [Set.mem_ofPred_eq, ideal_pair_span_eq_maximal_iff_cotangent, Set.mem_iUnion,
      SF, Finset.mem_filter, Finset.mem_univ, true_and, box, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff, f]
    exact ⟨fun h ↦ ⟨(f k₁, f k₂), h, rfl, rfl⟩, fun ⟨⟨u, v⟩, h, hu, hv⟩ ↦ by subst hu hv; exact h⟩
  have hdisj : ∀ uv₁ ∈ SF, ∀ uv₂ ∈ SF, uv₁ ≠ uv₂ → Disjoint (box uv₁) (box uv₂) := by
    intro uv₁ _ uv₂ _ hne
    rw [Set.disjoint_left]
    rintro ⟨k₁, k₂⟩ ⟨h₁a, h₁b⟩ ⟨h₂a, h₂b⟩
    exact hne (Prod.ext (h₁a.symm.trans h₂a) (h₁b.symm.trans h₂b))
  have hmeas_box : ∀ uv ∈ SF, MeasurableSet (box uv) := fun uv _ ↦
    ((isOpen_cotangentCoord_preimage p β hβ hirr {uv.1}).measurableSet).prod
      ((isOpen_cotangentCoord_preimage p β hβ hirr {uv.2}).measurableSet)
  have hpre : ∀ u : Fin 2 → 𝔽, f ⁻¹' {u} =
      { k | cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ k) ∈
        ({u} : Set (Fin 2 → 𝔽)) } :=
    fun u ↦ by ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, f]
               rw [cotangentCoordAddHom_apply]
  have hbox_val : ∀ uv : (Fin 2 → 𝔽) × (Fin 2 → 𝔽),
      ((idealHaar 𝔪).prod (idealHaar 𝔪)) (box uv) =
        (1 / ((p ^ β.natDegree : ℝ≥0∞) ^ 2)) * (1 / ((p ^ β.natDegree : ℝ≥0∞) ^ 2)) := fun uv ↦ by
    rw [Measure.prod_prod, hpre uv.1, hpre uv.2, idealHaar_cotangent_preimage,
      idealHaar_cotangent_preimage]
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one]
  have heme : ((idealHaar 𝔪).prod (idealHaar 𝔪))
      { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } =
      (SF.card : ℝ≥0∞) *
        ((1 / ((p ^ β.natDegree : ℝ≥0∞) ^ 2)) * (1 / ((p ^ β.natDegree : ℝ≥0∞) ^ 2))) := by
    rw [hset, measure_biUnion_finset hdisj hmeas_box, Finset.sum_congr rfl fun uv _ ↦ hbox_val uv,
      Finset.sum_const, nsmul_eq_mul]
  have hcard_𝔽 : Fintype.card 𝔽 = p ^ β.natDegree := by
    rw [← Nat.card_eq_fintype_card, natCard_residueField_localPieceRingBorel]
  have hSF : SF.card = ((p ^ β.natDegree) ^ 2 - 1) * ((p ^ β.natDegree) ^ 2 - p ^ β.natDegree) := by
    rw [card_spanning_pairs_fin2, hcard_𝔽]
  have hq1 : 1 ≤ p ^ β.natDegree := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hq2 : p ^ β.natDegree ≤ (p ^ β.natDegree) ^ 2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_left _ hq1
  let q : ℝ := (p : ℝ) ^ β.natDegree
  have hq_pos : 0 < q := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  rw [Measure.real, heme, hSF, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sub (le_trans hq1 hq2), Nat.cast_sub hq2]
  simp only [Nat.cast_pow, Nat.cast_one]
  change ((q ^ 2 - 1) * (q ^ 2 - q)) * ((1 / q ^ 2) * (1 / q ^ 2)) =
    (1 - 1 / q ^ 2) * (1 - 1 / q)
  field_simp [hq_pos.ne']

/-- Canonical `R`-linear isomorphism `matrixVecCoker X z ≃ₗ[R] R ⧸ Ideal.span {X 0 0, z 0}` for
`1 × 1` `X` and `1`-vector `z`. -/
noncomputable def matrixVecCokerOneEquiv {R : Type*} [CommRing R]
    (X : Matrix (Fin 1) (Fin 1) R) (z : Fin 1 → R) :
    matrixVecCoker X z ≃ₗ[R] (R ⧸ Ideal.span {X 0 0, z 0}) := by
  let J := Ideal.span {X 0 0, z 0}
  let φ : (Fin 1 → R) →ₗ[R] (R ⧸ J) := (Submodule.mkQ J).comp (LinearMap.proj (0 : Fin 1))
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective J q; exact ⟨fun _ ↦ r, rfl⟩
  have hφ_ker : LinearMap.ker φ = LinearMap.range (concatCols X (vecToCol z)).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk J (v 0) = 0 ↔
      ∃ u : Fin (1 + 1) → R, (concatCols X (vecToCol z)) *ᵥ u = v
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    refine ⟨fun ⟨c₁, c₂, hc⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · refine ⟨(Sum.elim (fun _ : Fin 1 ↦ c₁) (fun _ : Fin 1 ↦ c₂)) ∘ finSumFinEquiv.symm, ?_⟩
      ext i; fin_cases i
      change (concatCols X (vecToCol z) *ᵥ
        (Sum.elim (fun _ : Fin 1 ↦ c₁) (fun _ : Fin 1 ↦ c₂) ∘ finSumFinEquiv.symm)) 0 = v 0
      rw [mulVec_concatCols, Pi.add_apply, ← hc]
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Function.comp_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
        Sum.elim_inr, vecToCol_apply, mul_comm]
    · refine ⟨u (Fin.castAdd 1 0), u (Fin.natAdd 1 0), ?_⟩
      have h0 := congr_fun hu 0
      rw [mulVec_concatCols, Pi.add_apply] at h0
      simpa [mulVec, dotProduct, mul_comm] using h0
  exact (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)

private lemma isOpen_idealPair_span_eq_maximal :
    IsOpen { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } := by
  let _ : TopologicalSpace 𝔽 := ⊥
  have : DiscreteTopology 𝔽 := ⟨rfl⟩
  have hcont_f : Continuous (cotangentCoordAddHom p β hβ hirr) :=
    continuous_def.mpr fun S _ ↦ isOpen_cotangentCoord_preimage p β hβ hirr S
  have hP_eq : { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } =
      (Prod.map (cotangentCoordAddHom p β hβ hirr) (cotangentCoordAddHom p β hβ hirr)) ⁻¹'
        { uv : (Fin 2 → 𝔽) × (Fin 2 → 𝔽) | Submodule.span 𝔽 {uv.1, uv.2} = ⊤ } := by
    ext ⟨k₁, k₂⟩; exact ideal_pair_span_eq_maximal_iff_cotangent p β hβ hirr k₁ k₂
  rw [hP_eq]; exact (isOpen_discrete _).preimage (hcont_f.prodMap hcont_f)

private lemma ideal_ring_pair_span_eq_maximal_prob :
    ((idealHaar 𝔪).prod (ringHaar 𝒪)).real
      { kx : ↥𝔪 × 𝒪 | Ideal.span {kx.1.1, kx.2} = 𝔪 } =
      (1 / ((p : ℝ) ^ β.natDegree)) * (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) *
        (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  let P : Set (↥𝔪 × ↥𝔪) := { kk | Ideal.span {kk.1.1, kk.2.1} = 𝔪 }
  let E : Set (↥𝔪 × 𝒪) := { kx | Ideal.span {kx.1.1, kx.2} = 𝔪 }
  have hP_open : IsOpen P := isOpen_idealPair_span_eq_maximal p β hβ hirr
  let emb : ↥𝔪 × ↥𝔪 → ↥𝔪 × 𝒪 := Prod.map id Subtype.val
  have hE_meas : MeasurableSet E := by
    have h𝔪_meas : MeasurableSet (𝔪 : Set 𝒪) := by
      simpa [pow_one] using
        (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet
    have hemb_m : MeasurableEmbedding emb :=
      MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe h𝔪_meas)
    have hE_img : E = emb '' P := by
      ext ⟨k₁, x⟩; simp only [E, P, emb, Set.mem_ofPred_eq, Set.mem_image, Prod.exists,
        Prod.map_apply, id_eq, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨k₁, ⟨x, h ▸ Ideal.subset_span (by simp)⟩, h, rfl, rfl⟩,
        fun ⟨k₁', k₂', hk, h1, h2⟩ ↦ by subst h1 h2; exact hk⟩
    rw [hE_img]; exact hemb_m.measurableSet_image.mpr hP_open.measurableSet
  have hsec : ∀ k₁ : ↥𝔪, ringHaar 𝒪 (Prod.mk k₁ ⁻¹' E) =
      (1 / (p ^ β.natDegree : ℝ≥0∞)) * idealHaar 𝔪 (Prod.mk k₁ ⁻¹' P) := fun k₁ ↦ by
    have himg : Prod.mk k₁ ⁻¹' E = Subtype.val '' (Prod.mk k₁ ⁻¹' P) := by
      ext x; simp only [Set.mem_preimage, E, P, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨⟨x, h ▸ Ideal.subset_span (by simp)⟩, h, rfl⟩,
        fun ⟨k₂, hk₂, hval⟩ ↦ hval ▸ hk₂⟩
    rw [himg]
    exact ringHaar_image_maximalIdeal_coe p β hβ hirr
      (hP_open.measurableSet.preimage (continuous_const.prodMk continuous_id).measurable)
  have heme : ((idealHaar 𝔪).prod (ringHaar 𝒪)) E =
      (1 / (p ^ β.natDegree : ℝ≥0∞)) * ((idealHaar 𝔪).prod (idealHaar 𝔪)) P := by
    rw [Measure.prod_apply hE_meas, Measure.prod_apply hP_open.measurableSet]
    simp_rw [hsec]
    exact lintegral_const_mul _ (measurable_measure_prodMk_left hP_open.measurableSet)
  rw [Measure.real, heme, ENNReal.toReal_mul, ← Measure.real_def,
    idealPair_span_eq_maximal_prob, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, mul_assoc]

private lemma measurableSet_ideal_ring_pair_span_eq_maximal :
    MeasurableSet { kx : ↥𝔪 × 𝒪 | Ideal.span {kx.1.1, kx.2} = 𝔪 } := by
  have hP_open : IsOpen { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } :=
    isOpen_idealPair_span_eq_maximal p β hβ hirr
  have h𝔪_meas : MeasurableSet (𝔪 : Set 𝒪) := by
    simpa [pow_one] using (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet
  have hemb_m : MeasurableEmbedding (Prod.map (id : ↥𝔪 → ↥𝔪) (Subtype.val : ↥𝔪 → 𝒪)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe h𝔪_meas)
  have hE_img : { kx : ↥𝔪 × 𝒪 | Ideal.span {kx.1.1, kx.2} = 𝔪 } =
      Prod.map id Subtype.val '' { kk : ↥𝔪 × ↥𝔪 | Ideal.span {kk.1.1, kk.2.1} = 𝔪 } := by
    ext ⟨k₁, x⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨k₁, ⟨x, h ▸ Ideal.subset_span (by simp)⟩, h, rfl, rfl⟩,
      fun ⟨k₁', k₂', hk, h1, h2⟩ ↦ by subst h1 h2; exact hk⟩
  rw [hE_img]; exact hemb_m.measurableSet_image.mpr hP_open.measurableSet

/-- Entry `(0, 0)` of a `1 × 1` symmetric `idealHaar 𝔪` matrix preserves measure onto `idealHaar 𝔪`.
-/
theorem measurePreserving_symMatrixOne_eval :
    MeasurePreserving (fun K : SymMatrix ↥𝔪 1 ↦ K.1 0 0)
      (symMatrixMeasure (idealHaar 𝔪) 1) (idealHaar 𝔪) := by
  let p₀ : UpperTriIdx 1 := ⟨(0, 0), le_rfl⟩
  have hmp₁ : MeasurePreserving (symUpperMeasurableEquiv ↥𝔪 1).symm
      (Measure.pi fun _ : UpperTriIdx 1 ↦ idealHaar 𝔪) (symMatrixMeasure (idealHaar 𝔪) 1) :=
    ⟨(symUpperMeasurableEquiv ↥𝔪 1).symm.measurable, rfl⟩
  have hmp₃ : MeasurePreserving (fun u : UpperTriIdx 1 → ↥𝔪 ↦ u p₀)
      (Measure.pi fun _ : UpperTriIdx 1 ↦ idealHaar 𝔪) (idealHaar 𝔪) :=
    measurePreserving_eval (fun _ : UpperTriIdx 1 ↦ idealHaar 𝔪) p₀
  exact hmp₃.comp hmp₁.symm

private lemma measurePreserving_rectMatrixOne_eval :
    MeasurePreserving (fun K : Matrix (Fin 1) (Fin 1) ↥𝔪 ↦ K 0 0)
      (rectMatrixMeasure (idealHaar 𝔪) 1 1) (idealHaar 𝔪) := by
  have hmp₁ : MeasurePreserving (rectEntryMeasurableEquiv ↥𝔪 1 1)
      (Measure.pi fun _ : Fin 1 × Fin 1 ↦ idealHaar 𝔪) (rectMatrixMeasure (idealHaar 𝔪) 1 1) :=
    ⟨(rectEntryMeasurableEquiv ↥𝔪 1 1).measurable, rfl⟩
  have hmp₃ : MeasurePreserving (fun u : Fin 1 × Fin 1 → ↥𝔪 ↦ u (0, 0))
      (Measure.pi fun _ : Fin 1 × Fin 1 ↦ idealHaar 𝔪) (idealHaar 𝔪) :=
    measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ idealHaar 𝔪) (0, 0)
  exact hmp₃.comp hmp₁.symm

/-- `1 × 2` symmetric ideal-Haar probability `(1 / q) * (1 - 1 / q^2) * (1 - 1 / q)`
(`eq:DizzyCrow`, `main.tex` line 1086). -/
theorem symMatrixVec_one_iso_fq_prob :
    ((symMatrixMeasure (idealHaar 𝔪) 1).prod (vecMeasure (ringHaar 𝒪) 1)).real
      { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (1 / ((p : ℝ) ^ β.natDegree)) * (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) *
        (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  have hmpK := measurePreserving_symMatrixOne_eval p β hβ hirr
  have hmpZ : MeasurePreserving (fun z : Fin 1 → 𝒪 ↦ z 0)
      (vecMeasure (ringHaar 𝒪) 1) (ringHaar 𝒪) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ ringHaar 𝒪) 0
  let E : Set (↥𝔪 × 𝒪) := { kx | Ideal.span {kx.1.1, kx.2} = 𝔪 }
  have hpre : { Kz : SymMatrix ↥𝔪 1 × (Fin 1 → 𝒪) |
      Nonempty (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (Prod.map (fun K : SymMatrix ↥𝔪 1 ↦ K.1 0 0) (fun z : Fin 1 → 𝒪 ↦ z 0)) ⁻¹' E := by
    ext ⟨K, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, E]
    rw [← quot_ideal_iso_fq_iff p β hβ hirr]
    let eqv := (matrixVecCokerOneEquiv (K.map Subtype.val).1 z).restrictScalars (Polynomial ℤ)
    exact ⟨fun ⟨e⟩ ↦ ⟨eqv.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eqv.trans e⟩⟩
  rw [hpre, Measure.real,
    (hmpK.prod hmpZ).measure_preimage
      (measurableSet_ideal_ring_pair_span_eq_maximal p β hβ hirr).nullMeasurableSet,
    ← Measure.real_def, ideal_ring_pair_span_eq_maximal_prob]

/-- `1 × 2` rectangular ideal-Haar probability `(1 / q) * (1 - 1 / q^2) * (1 - 1 / q)`
(`eq:DizzyCrow2`, Appendix B.2). -/
theorem rectMatrixVec_one_iso_fq_prob :
    ((rectMatrixMeasure (idealHaar 𝔪) 1 1).prod (vecMeasure (ringHaar 𝒪) 1)).real
      { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val) Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (1 / ((p : ℝ) ^ β.natDegree)) * (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) *
        (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  have hmpK := measurePreserving_rectMatrixOne_eval p β hβ hirr
  have hmpZ : MeasurePreserving (fun z : Fin 1 → 𝒪 ↦ z 0)
      (vecMeasure (ringHaar 𝒪) 1) (ringHaar 𝒪) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ ringHaar 𝒪) 0
  let E : Set (↥𝔪 × 𝒪) := { kx | Ideal.span {kx.1.1, kx.2} = 𝔪 }
  have hpre : { Kz : Matrix (Fin 1) (Fin 1) ↥𝔪 × (Fin 1 → 𝒪) |
      Nonempty (matrixVecCoker (Kz.1.map Subtype.val) Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (Prod.map (fun K : Matrix (Fin 1) (Fin 1) ↥𝔪 ↦ K 0 0) (fun z : Fin 1 → 𝒪 ↦ z 0)) ⁻¹' E := by
    ext ⟨K, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, E]
    rw [← quot_ideal_iso_fq_iff p β hβ hirr]
    let eqv := (matrixVecCokerOneEquiv (K.map Subtype.val) z).restrictScalars (Polynomial ℤ)
    exact ⟨fun ⟨e⟩ ↦ ⟨eqv.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eqv.trans e⟩⟩
  rw [hpre, Measure.real,
    (hmpK.prod hmpZ).measure_preimage
      (measurableSet_ideal_ring_pair_span_eq_maximal p β hβ hirr).nullMeasurableSet,
    ← Measure.real_def, ideal_ring_pair_span_eq_maximal_prob]

/-! ### `2 × 3` symmetric and rectangular vector-cokernel probabilities
(`eq:ZenCity`, `eq:OccultDew2`) -/

private noncomputable def unitVecBasisChange (Z : Fin 2 → 𝒪) (hZ : ∃ i : Fin 2, Z i ∉ 𝔪) :
    Matrix (Fin 2) (Fin 2) 𝒪 × Matrix (Fin 2) (Fin 2) 𝒪 :=
  let _ := Classical.propDecidable
  if h0 : Z 0 ∉ 𝔪 then
    let u := ((IsLocalRing.notMem_maximalIdeal).mp h0).unit
    (!![((u⁻¹ : 𝒪ˣ) : 𝒪), 0; -Z 1 * ((u⁻¹ : 𝒪ˣ) : 𝒪), 1], !![Z 0, 0; Z 1, 1])
  else
    have h1 : Z 1 ∉ 𝔪 := Or.resolve_left (Fin.exists_fin_two.mp hZ) h0
    let u := ((IsLocalRing.notMem_maximalIdeal).mp h1).unit
    (!![0, ((u⁻¹ : 𝒪ˣ) : 𝒪); 1, -Z 0 * ((u⁻¹ : 𝒪ˣ) : 𝒪)], !![Z 0, 1; Z 1, 0])

private lemma unitVecBasisChange_mulVec (Z : Fin 2 → 𝒪) (hZ : ∃ i : Fin 2, Z i ∉ 𝔪) :
    (unitVecBasisChange p β hβ hirr Z hZ).1 *ᵥ Z = ![1, 0] := by
  classical
  dsimp only [unitVecBasisChange]
  by_cases h0 : Z 0 ∉ 𝔪
  · rw [dite_eq_left_of_eq_true (eq_true h0)]
    let hU : IsUnit (Z 0) := (IsLocalRing.notMem_maximalIdeal).mp h0
    have hm : ↑hU.unit⁻¹ * Z 0 = 1 := hU.val_inv_mul
    ext i; fin_cases i
    · simp only [mulVec, dotProduct, Fin.isValue, neg_mul, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, zero_mul, add_zero, hm]
    · simp only [mulVec, dotProduct, Fin.isValue, neg_mul, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two,
        Matrix.cons_val_zero, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd]
      calc -(Z 1 * ↑hU.unit⁻¹ * Z 0) + Z 1 = Z 1 * (1 - ↑hU.unit⁻¹ * Z 0) := by ring
        _ = 0 := by rw [hm, sub_self, mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h0)]
    have h1 : Z 1 ∉ 𝔪 := Or.resolve_left (Fin.exists_fin_two.mp hZ) h0
    let hU : IsUnit (Z 1) := (IsLocalRing.notMem_maximalIdeal).mp h1
    have hm : ↑hU.unit⁻¹ * Z 1 = 1 := hU.val_inv_mul
    ext i; fin_cases i
    · simp only [mulVec, dotProduct, Fin.isValue, neg_mul, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, zero_mul, zero_add, hm]
    · simp only [mulVec, dotProduct, Fin.isValue, neg_mul, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two,
        Matrix.cons_val_zero, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd]
      calc Z 0 + -(Z 0 * ↑hU.unit⁻¹ * Z 1) = Z 0 * (1 - ↑hU.unit⁻¹ * Z 1) := by ring
        _ = 0 := by rw [hm, sub_self, mul_zero]

private lemma unitVecBasisChange_inv (Z : Fin 2 → 𝒪) (hZ : ∃ i : Fin 2, Z i ∉ 𝔪) :
    (unitVecBasisChange p β hβ hirr Z hZ).1 * (unitVecBasisChange p β hβ hirr Z hZ).2 = 1 ∧
      (unitVecBasisChange p β hβ hirr Z hZ).2 * (unitVecBasisChange p β hβ hirr Z hZ).1 = 1 := by
  classical
  dsimp only [unitVecBasisChange]
  by_cases h0 : Z 0 ∉ 𝔪
  · rw [dite_eq_left_of_eq_true (eq_true h0)]
    let hU : IsUnit (Z 0) := (IsLocalRing.notMem_maximalIdeal).mp h0
    have hm : Z 0 * ↑hU.unit⁻¹ = 1 := hU.mul_val_inv
    have hm' : ↑hU.unit⁻¹ * Z 0 = 1 := hU.val_inv_mul
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, neg_mul, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, hm, hm', mul_neg, zero_mul, neg_zero, one_mul, mul_zero, mul_one,
        add_zero, zero_add, add_neg_cancel, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true])
    calc -(Z 1 * ↑hU.unit⁻¹ * Z 0) + Z 1 = Z 1 * (1 - ↑hU.unit⁻¹ * Z 0) := by ring
      _ = 0 := by rw [hm', sub_self, mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h0)]
    have h1 : Z 1 ∉ 𝔪 := Or.resolve_left (Fin.exists_fin_two.mp hZ) h0
    let hU : IsUnit (Z 1) := (IsLocalRing.notMem_maximalIdeal).mp h1
    have hm : Z 1 * ↑hU.unit⁻¹ = 1 := hU.mul_val_inv
    have hm' : ↑hU.unit⁻¹ * Z 1 = 1 := hU.val_inv_mul
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, neg_mul, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, hm, hm', mul_neg, zero_mul, neg_zero, one_mul, mul_zero, mul_one,
        add_zero, zero_add, add_neg_cancel, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true])
    calc Z 0 + -(Z 0 * ↑hU.unit⁻¹ * Z 1) = Z 0 * (1 - ↑hU.unit⁻¹ * Z 1) := by ring
      _ = 0 := by rw [hm', sub_self, mul_zero]

private noncomputable def matrixVecCokerFin2UnitEquiv (B : Matrix (Fin 2) (Fin 2) 𝒪) :
    matrixVecCoker B ![1, 0] ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {B 1 0, B 1 1}) := by
  let J := Ideal.span {B 1 0, B 1 1}
  let φ : (Fin 2 → 𝒪) →ₗ[𝒪] (𝒪 ⧸ J) := (Submodule.mkQ J).comp (LinearMap.proj (1 : Fin 2))
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective J q; exact ⟨![0, r], rfl⟩
  have hφ_ker : LinearMap.ker φ =
      LinearMap.range (concatCols B (vecToCol (![1, 0] : Fin 2 → 𝒪))).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk J (v 1) = 0 ↔
      ∃ u : Fin (2 + 1) → 𝒪, (concatCols B (vecToCol (![1, 0] : Fin 2 → 𝒪))) *ᵥ u = v
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    refine ⟨fun ⟨c₀, c₁, hc⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · refine ⟨(Sum.elim ![c₀, c₁] (fun _ : Fin 1 ↦ v 0 - (B 0 0 * c₀ + B 0 1 * c₁))) ∘
          finSumFinEquiv.symm, ?_⟩
      ext i; fin_cases i
      · change (concatCols B (vecToCol ![1, 0]) *ᵥ
          (Sum.elim ![c₀, c₁] (fun _ : Fin 1 ↦ v 0 - (B 0 0 * c₀ + B 0 1 * c₁)) ∘
            finSumFinEquiv.symm)) 0 = v 0
        rw [mulVec_concatCols, Pi.add_apply]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Function.comp_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
          Sum.elim_inr, vecToCol_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
          Fin.sum_univ_one]
        ring
      · change (concatCols B (vecToCol ![1, 0]) *ᵥ
          (Sum.elim ![c₀, c₁] (fun _ : Fin 1 ↦ v 0 - (B 0 0 * c₀ + B 0 1 * c₁)) ∘
            finSumFinEquiv.symm)) 1 = v 1
        rw [mulVec_concatCols, Pi.add_apply, ← hc]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Function.comp_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
          Sum.elim_inr, vecToCol_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.sum_univ_one, mul_zero, add_zero, mul_comm]
    · refine ⟨u (Fin.castAdd 1 0), u (Fin.castAdd 1 1), ?_⟩
      have h1 := congr_fun hu 1
      rw [mulVec_concatCols, Pi.add_apply] at h1
      simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  exact (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)

private noncomputable def matrixVecCoker_mulLeftRight_equiv {n : ℕ}
    (G Ginv K Rmat Rinv : Matrix (Fin n) (Fin n) 𝒪)
    (hGL : G * Ginv = 1) (hGR : Ginv * G = 1) (hRL : Rmat * Rinv = 1)
    (Z : Fin n → 𝒪) :
    matrixVecCoker (G * K * Rmat) (G *ᵥ Z) ≃ₗ[𝒪] matrixVecCoker K Z := by
  let L := G.mulVecLin
  let Linv := Ginv.mulVecLin
  have hLinv1 : Linv ∘ₗ L = LinearMap.id := LinearMap.ext fun v ↦ by
    change Ginv *ᵥ (G *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hGR, Matrix.one_mulVec]
  have hLinv2 : L ∘ₗ Linv = LinearMap.id := LinearMap.ext fun v ↦ by
    change G *ᵥ (Ginv *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hGL, Matrix.one_mulVec]
  let eV : (Fin n → 𝒪) ≃ₗ[𝒪] (Fin n → 𝒪) := LinearEquiv.ofLinearMap Linv L hLinv1 hLinv2
  have hmap_range :
      (LinearMap.range (concatCols (G * K * Rmat) (vecToCol (G *ᵥ Z))).mulVecLin).map
        eV.toLinearMap = LinearMap.range (concatCols K (vecToCol Z)).mulVecLin := by
    rw [range_mulVecLin_concatCols, range_mulVecLin_concatCols, Submodule.map_sup,
      range_mulVecLin_vecToCol, range_mulVecLin_vecToCol, Submodule.map_span]
    congr 1
    · apply le_antisymm
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨Rmat *ᵥ u, ?_⟩
        change K *ᵥ (Rmat *ᵥ u) = Ginv *ᵥ ((G * K * Rmat) *ᵥ u)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc G K Rmat,
          ← Matrix.mul_assoc Ginv G (K * Rmat), hGR, Matrix.one_mul]
      · rintro _ ⟨u, rfl⟩
        refine ⟨(G * K * Rmat) *ᵥ (Rinv *ᵥ u), ⟨Rinv *ᵥ u, rfl⟩, ?_⟩
        change Ginv *ᵥ ((G * K * Rmat) *ᵥ (Rinv *ᵥ u)) = K *ᵥ u
        have hmat : Ginv * (G * K * Rmat) * Rinv = K := by
          calc Ginv * (G * K * Rmat) * Rinv
              = (Ginv * G) * (K * (Rmat * Rinv)) := by simp only [Matrix.mul_assoc]
            _ = K := by rw [hGR, hRL, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
    · simp only [Set.image_singleton]
      have hGZ : eV (G *ᵥ Z) = Z := by
        change Ginv *ᵥ (G *ᵥ Z) = Z
        rw [Matrix.mulVec_mulVec, hGR, Matrix.one_mulVec]
      exact congrArg (fun x ↦ Submodule.span 𝒪 ({x} : Set (Fin n → 𝒪))) hGZ
  exact Submodule.Quotient.equiv _ _ eV hmap_range

private lemma ideal_leftMul_measurePreserving {G Ginv : Matrix (Fin 2) (Fin 2) 𝒪}
    (hGL : G * Ginv = 1) (hGR : Ginv * G = 1) :
    MeasurePreserving (fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦
        (Matrix.of fun i j ↦ ⟨(G * K.map Subtype.val) i j, by
          simp only [Matrix.mul_apply, Matrix.map_apply]
          exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left 𝔪 _ (K k j).2⟩ :
          Matrix (Fin 2) (Fin 2) ↥𝔪))
      (rectMatrixMeasure (idealHaar 𝔪) 2 2) (rectMatrixMeasure (idealHaar 𝔪) 2 2) := by
  let φ : Matrix (Fin 2) (Fin 2) ↥𝔪 →+ Matrix (Fin 2) (Fin 2) ↥𝔪 :=
    { toFun := fun K ↦ Matrix.of fun i j ↦ ⟨(G * K.map Subtype.val) i j, by
        simp only [Matrix.mul_apply, Matrix.map_apply]
        exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left 𝔪 _ (K k j).2⟩
      map_zero' := by ext i j; simp
      map_add' := fun K₁ K₂ ↦ by
        ext i j; simp only [Matrix.add_apply, AddMemClass.coe_add, Matrix.mul_apply,
          Matrix.map_apply, mul_add, Finset.sum_add_distrib, Matrix.of_apply] }
  have hcont : Continuous φ := by
    refine continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _
    change Continuous fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦ ∑ k : Fin 2, G i k * (K k j).1
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply_apply k j))
  have hbij : Function.Bijective φ := by
    let ψ : Matrix (Fin 2) (Fin 2) ↥𝔪 → Matrix (Fin 2) (Fin 2) ↥𝔪 :=
      fun K ↦ Matrix.of fun i j ↦ ⟨(Ginv * K.map Subtype.val) i j, by
        simp only [Matrix.mul_apply, Matrix.map_apply]
        exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left 𝔪 _ (K k j).2⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun K ↦ ?_, fun K ↦ ?_⟩ <;>
    · ext i j; simp only [φ, ψ, AddMonoidHom.coe_mk, Matrix.of_apply]
      have hm : ∀ (A B : Matrix (Fin 2) (Fin 2) 𝒪) (M : Matrix (Fin 2) (Fin 2) ↥𝔪),
          A * B = 1 → (A * (Matrix.of fun r c ↦ (B * M.map Subtype.val) r c)) i j = (M i j).1 := by
        intro A B M hAB
        have hof : (Matrix.of fun r c ↦ (B * M.map Subtype.val) r c) = B * M.map Subtype.val := rfl
        rw [hof, ← Matrix.mul_assoc, hAB, Matrix.one_mul]; rfl
      first | exact hm Ginv G K hGR | exact hm G Ginv K hGL
  have hhaar : rectMatrixMeasure (idealHaar 𝔪) 2 2 =
      Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix (Fin 2) (Fin 2) ↥𝔪)) :=
    rectMatrixMeasure_addHaar_eq_addHaar ↥𝔪 2 2
  rw [hhaar]
  have hmp_top : IsProbabilityMeasure (Measure.addHaarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix (Fin 2) (Fin 2) ↥𝔪))) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  exact φ.measurePreserving hcont hbij.surjective (by simp [measure_univ])

private lemma ideal_conjSym_measurePreserving {G Ginv : Matrix (Fin 2) (Fin 2) 𝒪}
    (hGL : G * Ginv = 1) (hGR : Ginv * G = 1) :
    MeasurePreserving (fun K : SymMatrix ↥𝔪 2 ↦
        (⟨Matrix.of fun i j ↦ ⟨(G * K.1.map Subtype.val * Gᵀ) i j, by
          simp only [Matrix.mul_apply, Matrix.map_apply]
          exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_right _ 𝔪
            (Ideal.sum_mem _ fun b _ ↦ Ideal.mul_mem_left 𝔪 _ (K.1 b a).2)⟩, by
          rw [Matrix.IsSymm]; ext i j
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          have hsym : (G * K.1.map Subtype.val * Gᵀ)ᵀ = G * K.1.map Subtype.val * Gᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.IsSymm.map K.2 Subtype.val, Matrix.mul_assoc]
          exact congr_fun (congr_fun hsym i) j⟩ : SymMatrix ↥𝔪 2))
      (symMatrixMeasure (idealHaar 𝔪) 2) (symMatrixMeasure (idealHaar 𝔪) 2) := by
  let φ : SymMatrix ↥𝔪 2 →+ SymMatrix ↥𝔪 2 :=
    { toFun := fun K ↦
        ⟨Matrix.of fun i j ↦ ⟨(G * K.1.map Subtype.val * Gᵀ) i j, by
          simp only [Matrix.mul_apply, Matrix.map_apply]
          exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_right _ 𝔪
            (Ideal.sum_mem _ fun b _ ↦ Ideal.mul_mem_left 𝔪 _ (K.1 b a).2)⟩, by
          rw [Matrix.IsSymm]; ext i j
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          have hsym : (G * K.1.map Subtype.val * Gᵀ)ᵀ = G * K.1.map Subtype.val * Gᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.IsSymm.map K.2 Subtype.val, Matrix.mul_assoc]
          exact congr_fun (congr_fun hsym i) j⟩
      map_zero' := by ext i j; simp
      map_add' := fun K₁ K₂ ↦ by
        ext i j
        change (G * ((K₁.1 + K₂.1).map Subtype.val) * Gᵀ) i j =
          (G * K₁.1.map Subtype.val * Gᵀ) i j + (G * K₂.1.map Subtype.val * Gᵀ) i j
        have hmap_add : (K₁.1 + K₂.1).map Subtype.val =
            K₁.1.map Subtype.val + K₂.1.map Subtype.val := by ext r c; rfl
        rw [hmap_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] }
  have hcont : Continuous φ := by
    let h := symUpperHomeomorph ↥𝔪 2
    rw [← h.comp_continuous_iff]
    refine continuous_pi fun pIdx ↦ Continuous.subtype_mk ?_ _
    have hcoord : ∀ a b : Fin 2, Continuous fun K : SymMatrix ↥𝔪 2 ↦ (K.1 b a).1 := fun a b ↦ by
      by_cases hab : b ≤ a
      · have heq : (fun K : SymMatrix ↥𝔪 2 ↦ (K.1 b a).1) =
            fun K ↦ (h K ⟨(b, a), hab⟩).1 := rfl
        rw [heq]
        exact continuous_subtype_val.comp
          (Continuous.comp (continuous_apply (⟨(b, a), hab⟩ : UpperTriIdx 2)) h.continuous)
      · have hba : a ≤ b := le_of_not_ge hab
        have heq : (fun K : SymMatrix ↥𝔪 2 ↦ (K.1 b a).1) =
            fun K ↦ (h K ⟨(a, b), hba⟩).1 := funext fun K ↦ congrArg Subtype.val (K.2.apply a b)
        rw [heq]
        exact continuous_subtype_val.comp
          (Continuous.comp (continuous_apply (⟨(a, b), hba⟩ : UpperTriIdx 2)) h.continuous)
    change Continuous fun K : SymMatrix ↥𝔪 2 ↦
      ∑ a : Fin 2, (∑ b : Fin 2, G pIdx.1.1 b * (K.1 b a).1) * G pIdx.1.2 a
    exact continuous_finsetSum _ fun a _ ↦
      (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (hcoord a b)).mul continuous_const
  have hinv_T₁ : Gᵀ * Ginvᵀ = 1 := by rw [← Matrix.transpose_mul, hGR, Matrix.transpose_one]
  have hinv_T₂ : Ginvᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGL, Matrix.transpose_one]
  have hbij : Function.Bijective φ := by
    let ψ : SymMatrix ↥𝔪 2 → SymMatrix ↥𝔪 2 := fun K ↦
      ⟨Matrix.of fun i j ↦ ⟨(Ginv * K.1.map Subtype.val * Ginvᵀ) i j, by
        simp only [Matrix.mul_apply, Matrix.map_apply]
        exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_right _ 𝔪
          (Ideal.sum_mem _ fun b _ ↦ Ideal.mul_mem_left 𝔪 _ (K.1 b a).2)⟩, by
        rw [Matrix.IsSymm]; ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        have hsym : (Ginv * K.1.map Subtype.val * Ginvᵀ)ᵀ = Ginv * K.1.map Subtype.val * Ginvᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.IsSymm.map K.2 Subtype.val, Matrix.mul_assoc]
        exact congr_fun (congr_fun hsym i) j⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun K ↦ ?_, fun K ↦ ?_⟩ <;>
    · ext i j; simp only [φ, ψ, AddMonoidHom.coe_mk, Matrix.of_apply]
      have hm : ∀ (A B : Matrix (Fin 2) (Fin 2) 𝒪) (M : SymMatrix ↥𝔪 2),
          A * B = 1 → Bᵀ * Aᵀ = 1 →
          (A * (Matrix.of fun r c ↦ (B * M.1.map Subtype.val * Bᵀ) r c) * Aᵀ) i j =
            (M.1 i j).1 := by
        intro A B M hAB hBT
        have hof : (Matrix.of fun r c ↦ (B * M.1.map Subtype.val * Bᵀ) r c) =
            B * M.1.map Subtype.val * Bᵀ := rfl
        rw [hof]
        have hcalc : A * (B * M.1.map Subtype.val * Bᵀ) * Aᵀ = M.1.map Subtype.val := by
          calc A * (B * M.1.map Subtype.val * Bᵀ) * Aᵀ
              = (A * B) * M.1.map Subtype.val * (Bᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
            _ = M.1.map Subtype.val := by rw [hAB, hBT, Matrix.one_mul, Matrix.mul_one]
        rw [hcalc]; rfl
      first | exact hm Ginv G K hGR hinv_T₁ | exact hm G Ginv K hGL hinv_T₂
  have hhaar : symMatrixMeasure (idealHaar 𝔪) 2 =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (SymMatrix ↥𝔪 2)) :=
    symMatrixMeasure_addHaar_eq_addHaar ↥𝔪 2
  rw [hhaar]
  have hmp_top : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (SymMatrix ↥𝔪 2))) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  exact φ.measurePreserving hcont hbij.surjective (by simp [measure_univ])

private lemma symMatrix2_row1_measurePreserving :
    MeasurePreserving (fun K : SymMatrix ↥𝔪 2 ↦ (K.1 1 0, K.1 1 1))
      (symMatrixMeasure (idealHaar 𝔪) 2) ((idealHaar 𝔪).prod (idealHaar 𝔪)) := by
  let p₁ : UpperTriIdx 2 := ⟨(0, 1), by decide⟩
  let p₂ : UpperTriIdx 2 := ⟨(1, 1), le_rfl⟩
  let f : (UpperTriIdx 2 → ↥𝔪) → ↥𝔪 × ↥𝔪 := fun u ↦ (u p₁, u p₂)
  have hcomp : (fun K : SymMatrix ↥𝔪 2 ↦ (K.1 1 0, K.1 1 1)) =
      f ∘ symUpperMeasurableEquiv ↥𝔪 2 :=
    funext fun K ↦ Prod.ext (K.2.apply 0 1) rfl
  have hmp₁ : MeasurePreserving (symUpperMeasurableEquiv ↥𝔪 2)
      (symMatrixMeasure (idealHaar 𝔪) 2) (Measure.pi fun _ : UpperTriIdx 2 ↦ idealHaar 𝔪) :=
    ⟨(symUpperMeasurableEquiv ↥𝔪 2).measurable, by
      rw [symMatrixMeasure_def, Measure.map_map (symUpperMeasurableEquiv ↥𝔪 2).measurable
        (symUpperMeasurableEquiv ↥𝔪 2).symm.measurable]
      simp⟩
  have hmp_f : MeasurePreserving f (Measure.pi fun _ : UpperTriIdx 2 ↦ idealHaar 𝔪)
      ((idealHaar 𝔪).prod (idealHaar 𝔪)) := by
    refine ⟨(measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂), ?_⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hpre : f ⁻¹' (s ×ˢ t) = Set.univ.pi (fun p : UpperTriIdx 2 ↦
        if p = p₁ then s else if p = p₂ then t else Set.univ) := by
      ext u; simp only [f, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      refine ⟨fun ⟨hu₁, hu₂⟩ p ↦ ?_, fun hu ↦ ?_⟩
      · split_ifs with h1 h2
        · exact h1 ▸ hu₁
        · exact h2 ▸ hu₂
        · trivial
      · have hp1 := hu p₁; have hp2 := hu p₂
        have hne : p₂ ≠ p₁ := by simp [p₁, p₂, Subtype.ext_iff]
        simpa [hne] using ⟨hp1, hp2⟩
    rw [Measure.map_apply ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂)) (hs.prod ht),
      hpre, Measure.pi_pi]
    have hneq : p₁ ≠ p₂ := by simp [p₁, p₂, Subtype.ext_iff]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁),
      ← Finset.mul_prod_erase (Finset.univ.erase p₁) _
        (Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ _⟩)]
    have hrest : ∏ p ∈ (Finset.univ.erase p₁).erase p₂,
        idealHaar 𝔪 (if p = p₁ then s else if p = p₂ then t else Set.univ) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hp
        simp [hp.1, hp.2.1]
    simp [hneq.symm, hrest]
  rw [hcomp]; exact hmp_f.comp hmp₁

private lemma rectMatrix2_row1_measurePreserving :
    MeasurePreserving (fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦ (K 1 0, K 1 1))
      (rectMatrixMeasure (idealHaar 𝔪) 2 2) ((idealHaar 𝔪).prod (idealHaar 𝔪)) := by
  let q₁ : Fin 2 × Fin 2 := (1, 0)
  let q₂ : Fin 2 × Fin 2 := (1, 1)
  let f : (Fin 2 × Fin 2 → ↥𝔪) → ↥𝔪 × ↥𝔪 := fun u ↦ (u q₁, u q₂)
  have hcomp : (fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦ (K 1 0, K 1 1)) =
      f ∘ (rectEntryMeasurableEquiv ↥𝔪 2 2).symm := rfl
  have hmp₁ : MeasurePreserving (rectEntryMeasurableEquiv ↥𝔪 2 2).symm
      (rectMatrixMeasure (idealHaar 𝔪) 2 2) (Measure.pi fun _ : Fin 2 × Fin 2 ↦ idealHaar 𝔪) :=
    ⟨(rectEntryMeasurableEquiv ↥𝔪 2 2).symm.measurable, by
      rw [rectMatrixMeasure_def, Measure.map_map (rectEntryMeasurableEquiv ↥𝔪 2 2).symm.measurable
        (rectEntryMeasurableEquiv ↥𝔪 2 2).measurable]
      simp⟩
  have hmp_f : MeasurePreserving f (Measure.pi fun _ : Fin 2 × Fin 2 ↦ idealHaar 𝔪)
      ((idealHaar 𝔪).prod (idealHaar 𝔪)) := by
    refine ⟨(measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂), ?_⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hpre : f ⁻¹' (s ×ˢ t) = Set.univ.pi (fun p : Fin 2 × Fin 2 ↦
        if p = q₁ then s else if p = q₂ then t else Set.univ) := by
      ext u; simp only [f, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      refine ⟨fun ⟨hu₁, hu₂⟩ p ↦ ?_, fun hu ↦ ?_⟩
      · split_ifs with h1 h2
        · exact h1 ▸ hu₁
        · exact h2 ▸ hu₂
        · trivial
      · have hp1 := hu q₁; have hp2 := hu q₂
        have hne : q₂ ≠ q₁ := by decide
        simpa [hne] using ⟨hp1, hp2⟩
    rw [Measure.map_apply ((measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂))
        (hs.prod ht), hpre, Measure.pi_pi]
    have hneq : q₁ ≠ q₂ := by decide
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₁),
      ← Finset.mul_prod_erase (Finset.univ.erase q₁) _
        (Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ _⟩)]
    have hrest : ∏ p ∈ (Finset.univ.erase q₁).erase q₂,
        idealHaar 𝔪 (if p = q₁ then s else if p = q₂ then t else Set.univ) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hp
        simp [hp.1, hp.2.1]
    simp [hneq.symm, hrest]
  rw [hcomp]; exact hmp_f.comp hmp₁

private lemma vecMeasure_two_exists_notMem_maximal :
    (vecMeasure (ringHaar 𝒪) 2).real { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } =
      1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2) := by
  have hcompl : { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } =
      (Set.univ.pi fun _ : Fin 2 ↦ (𝔪 : Set 𝒪))ᶜ := by
    ext Z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      SetLike.mem_coe, forall_true_left, not_forall]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ (𝔪 : Set 𝒪)) :=
    MeasurableSet.univ_pi fun _ ↦ by
      simpa [pow_one] using
        (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet
  rw [hcompl, probReal_compl_eq_one_sub hmeas, Measure.real, vecMeasure_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ringHaar_maximalIdeal,
    ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  ring

private lemma matrixVecCoker_two_of_all_mem_maximal {K : Matrix (Fin 2) (Fin 2) ↥𝔪}
    {Z : Fin 2 → 𝒪} (hZ : ∀ i : Fin 2, Z i ∈ 𝔪) :
    ¬ Nonempty (matrixVecCoker (K.map Subtype.val) Z ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) := by
  rintro ⟨e⟩
  have hcard_fq : Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) = p ^ β.natDegree := by
    simpa [pow_one] using natCard_polyZModQuot_pow p β hβ 1
  have hrank :
      ((concatCols (K.map Subtype.val) (vecToCol Z)).map (IsLocalRing.residue 𝒪)).rank = 0 := by
    have h0 : (concatCols (K.map Subtype.val) (vecToCol Z)).map (IsLocalRing.residue 𝒪) = 0 := by
      ext i j; simp only [Matrix.map_apply, concatCols_apply, Matrix.zero_apply]
      rcases finSumFinEquiv.symm j with j₁ | j₂
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (K i j₁).2
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hZ i)
    rw [h0, Matrix.rank_zero]
  have hsurj : Function.Surjective
      (matrixCokerToResidue (concatCols (K.map Subtype.val) (vecToCol Z))) :=
    surjective_matrixCokerToResidue _
  have hcard_res : Nat.card (matrixCoker ((concatCols (K.map Subtype.val) (vecToCol Z)).map
      (IsLocalRing.residue 𝒪))) = (p ^ β.natDegree) ^ 2 := by
    rw [natCard_matrixCoker_field, card_residueField_localPieceRingBorel, hrank, tsub_zero]
  have hle : (p ^ β.natDegree) ^ 2 ≤ p ^ β.natDegree := by
    have hfq_fin : Finite (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) :=
      Nat.finite_of_card_ne_zero (by
        rw [hcard_fq]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    let _ : Finite (matrixVecCoker (K.map Subtype.val) Z) := Finite.of_equiv _ e.symm.toEquiv
    have := Nat.card_le_card_of_surjective _ hsurj
    rwa [hcard_res, Nat.card_congr e.toEquiv, hcard_fq] at this
  have hgt1 : 1 < p ^ β.natDegree :=
    one_lt_pow₀ (Fact.out : p.Prime).one_lt
      (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible_mod p hβ hirr))
  nlinarith

/-- `2 × 3` symmetric ideal-Haar probability `(1 - 1 / q^2)^2 * (1 - 1 / q)` (`eq:ZenCity`,
`main.tex` line 1113). -/
theorem symMatrixVec_two_iso_fq_prob :
    ((symMatrixMeasure (idealHaar 𝔪) 2).prod (vecMeasure (ringHaar 𝒪) 2)).real
      { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) ^ 2 * (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  classical
  let E : Set (SymMatrix ↥𝔪 2 × (Fin 2 → 𝒪)) :=
    { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val).1 Kz.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  have hE_meas : MeasurableSet E := by
    let toBig : SymMatrix ↥𝔪 2 × (Fin 2 → 𝒪) → SymMatrix 𝒪 2 × (Fin 2 → 𝒪) :=
      Prod.map (fun K ↦ K.map Subtype.val) id
    have htoBig_left : Measurable (fun K : SymMatrix ↥𝔪 2 ↦ K.map Subtype.val) :=
      Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦
        measurable_subtype_coe.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_subtype_coe))
    have htoBig : Measurable toBig := htoBig_left.prodMap measurable_id
    change MeasurableSet (toBig ⁻¹' { Mζ | Nonempty (matrixVecCoker Mζ.1.1 Mζ.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
    exact (measurableSet_symMatrixVecCoker_iso_fq p β hβ hirr 2).preimage htoBig
  let P : Set (↥𝔪 × ↥𝔪) := { kk | Ideal.span {kk.1.1, kk.2.1} = 𝔪 }
  have hP_meas : MeasurableSet P := (isOpen_idealPair_span_eq_maximal p β hβ hirr).measurableSet
  have hsec : ∀ Z : Fin 2 → 𝒪, symMatrixMeasure (idealHaar 𝔪) 2 ((fun K ↦ (K, Z)) ⁻¹' E) =
      if ∃ i : Fin 2, Z i ∉ 𝔪 then ((idealHaar 𝔪).prod (idealHaar 𝔪)) P else 0 := fun Z ↦ by
    by_cases hZ : ∃ i : Fin 2, Z i ∉ 𝔪
    · rw [ite_eq_left hZ]
      obtain ⟨hGL, hGR⟩ := unitVecBasisChange_inv p β hβ hirr Z hZ
      let G := (unitVecBasisChange p β hβ hirr Z hZ).1
      let Ginv := (unitVecBasisChange p β hβ hirr Z hZ).2
      have hGZ : G *ᵥ Z = ![1, 0] := unitVecBasisChange_mulVec p β hβ hirr Z hZ
      have hGT : Gᵀ * Ginvᵀ = 1 := by rw [← Matrix.transpose_mul, hGR, Matrix.transpose_one]
      let T : SymMatrix ↥𝔪 2 → SymMatrix ↥𝔪 2 := fun K ↦
        ⟨Matrix.of fun i j ↦ ⟨(G * K.1.map Subtype.val * Gᵀ) i j, by
          simp only [Matrix.mul_apply, Matrix.map_apply]
          exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_right _ 𝔪
            (Ideal.sum_mem _ fun b _ ↦ Ideal.mul_mem_left 𝔪 _ (K.1 b a).2)⟩, by
          rw [Matrix.IsSymm]; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
          have hsym : (G * K.1.map Subtype.val * Gᵀ)ᵀ = G * K.1.map Subtype.val * Gᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.IsSymm.map K.2 Subtype.val, Matrix.mul_assoc]
          exact congr_fun (congr_fun hsym i) j⟩
      have hmpT := ideal_conjSym_measurePreserving p β hβ hirr hGL hGR
      have hmpR := symMatrix2_row1_measurePreserving p β hβ hirr
      have hpre : (fun K ↦ (K, Z)) ⁻¹' E =
          ((fun K : SymMatrix ↥𝔪 2 ↦ (K.1 1 0, K.1 1 1)) ∘ T) ⁻¹' P := by
        ext K; simp only [Set.mem_preimage, E, P, Set.mem_ofPred_eq, Function.comp_apply]
        have hTK : (T K).1.map Subtype.val = G * K.1.map Subtype.val * Gᵀ := rfl
        let e1 := (matrixVecCoker_mulLeftRight_equiv p β hβ hirr G Ginv (K.1.map Subtype.val)
          Gᵀ Ginvᵀ hGL hGR hGT Z).restrictScalars (Polynomial ℤ)
        have hGZ' : matrixVecCoker (G * K.1.map Subtype.val * Gᵀ) (G *ᵥ Z) ≃ₗ[Polynomial ℤ]
            (𝒪 ⧸ Ideal.span {((T K).1 1 0).1, ((T K).1 1 1).1}) := by
          rw [← hTK, hGZ]
          exact (matrixVecCokerFin2UnitEquiv p β hβ hirr
            ((T K).1.map Subtype.val)).restrictScalars (Polynomial ℤ)
        rw [← quot_ideal_iso_fq_iff p β hβ hirr]
        exact ⟨fun ⟨e⟩ ↦ ⟨hGZ'.symm.trans (e1.trans e)⟩,
          fun ⟨e⟩ ↦ ⟨e1.symm.trans (hGZ'.trans e)⟩⟩
      rw [hpre, (hmpR.comp hmpT).measure_preimage hP_meas.nullMeasurableSet]
    · rw [ite_eq_right hZ]
      push Not at hZ
      have hemp : (fun K : SymMatrix ↥𝔪 2 ↦ (K, Z)) ⁻¹' E = ∅ := by
        ext K
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact matrixVecCoker_two_of_all_mem_maximal p β hβ hirr hZ
      rw [hemp, measure_empty]
  have hU_meas : MeasurableSet { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } := by
    have heq : { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } =
        (Set.univ.pi fun _ : Fin 2 ↦ (𝔪 : Set 𝒪))ᶜ := by
      ext Z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
        SetLike.mem_coe, forall_true_left, not_forall]
    rw [heq]; exact (MeasurableSet.univ_pi fun _ ↦ by
      simpa [pow_one] using
        (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet).compl
  have heme : ((symMatrixMeasure (idealHaar 𝔪) 2).prod (vecMeasure (ringHaar 𝒪) 2)) E =
      ((idealHaar 𝔪).prod (idealHaar 𝔪)) P *
        vecMeasure (ringHaar 𝒪) 2 { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } := by
    rw [Measure.prod_apply_symm hE_meas]
    have hfun : (fun Z : Fin 2 → 𝒪 ↦ symMatrixMeasure (idealHaar 𝔪) 2 ((fun K ↦ (K, Z)) ⁻¹' E)) =
        Set.indicator { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 }
          (fun _ ↦ ((idealHaar 𝔪).prod (idealHaar 𝔪)) P) := by
      ext Z; rw [hsec Z, Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
    rw [hfun, lintegral_indicator hU_meas, lintegral_const, Measure.restrict_apply .univ,
      Set.univ_inter]
  rw [Measure.real, heme, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    idealPair_span_eq_maximal_prob, vecMeasure_two_exists_notMem_maximal]
  ring

/-- `2 × 3` rectangular ideal-Haar probability `(1 - 1 / q^2)^2 * (1 - 1 / q)` (`eq:OccultDew2`,
Appendix B.2). -/
theorem rectMatrixVec_two_iso_fq_prob :
    ((rectMatrixMeasure (idealHaar 𝔪) 2 2).prod (vecMeasure (ringHaar 𝒪) 2)).real
      { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val) Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (1 - 1 / (((p : ℝ) ^ β.natDegree) ^ 2)) ^ 2 * (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
  classical
  let E : Set (Matrix (Fin 2) (Fin 2) ↥𝔪 × (Fin 2 → 𝒪)) :=
    { Kz | Nonempty (matrixVecCoker (Kz.1.map Subtype.val) Kz.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  have hE_meas : MeasurableSet E := by
    let toBig : Matrix (Fin 2) (Fin 2) ↥𝔪 × (Fin 2 → 𝒪) → Matrix (Fin 2) (Fin 2) 𝒪 × (Fin 2 → 𝒪) :=
      Prod.map (fun K ↦ K.map Subtype.val) id
    have htoBig : Measurable toBig :=
      (Measurable.of_eval_matrix _ fun i j ↦
        measurable_subtype_coe.comp (Matrix.measurable_apply (i := i) (j := j))).prodMap
        measurable_id
    change MeasurableSet (toBig ⁻¹' { Mζ | Nonempty (matrixVecCoker Mζ.1 Mζ.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
    exact (measurableSet_matrixVecCoker_iso_fq p β hβ hirr 2 2).preimage htoBig
  let P : Set (↥𝔪 × ↥𝔪) := { kk | Ideal.span {kk.1.1, kk.2.1} = 𝔪 }
  have hP_meas : MeasurableSet P := (isOpen_idealPair_span_eq_maximal p β hβ hirr).measurableSet
  have hsec : ∀ Z : Fin 2 → 𝒪, rectMatrixMeasure (idealHaar 𝔪) 2 2 ((fun K ↦ (K, Z)) ⁻¹' E) =
      if ∃ i : Fin 2, Z i ∉ 𝔪 then ((idealHaar 𝔪).prod (idealHaar 𝔪)) P else 0 := fun Z ↦ by
    by_cases hZ : ∃ i : Fin 2, Z i ∉ 𝔪
    · rw [ite_eq_left hZ]
      obtain ⟨hGL, hGR⟩ := unitVecBasisChange_inv p β hβ hirr Z hZ
      let G := (unitVecBasisChange p β hβ hirr Z hZ).1
      let Ginv := (unitVecBasisChange p β hβ hirr Z hZ).2
      have hGZ : G *ᵥ Z = ![1, 0] := unitVecBasisChange_mulVec p β hβ hirr Z hZ
      let T : Matrix (Fin 2) (Fin 2) ↥𝔪 → Matrix (Fin 2) (Fin 2) ↥𝔪 := fun K ↦
        Matrix.of fun i j ↦ ⟨(G * K.map Subtype.val) i j, by
          simp only [Matrix.mul_apply, Matrix.map_apply]
          exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left 𝔪 _ (K k j).2⟩
      have hmpT := ideal_leftMul_measurePreserving p β hβ hirr hGL hGR
      have hmpR := rectMatrix2_row1_measurePreserving p β hβ hirr
      have hpre : (fun K ↦ (K, Z)) ⁻¹' E =
          ((fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦ (K 1 0, K 1 1)) ∘ T) ⁻¹' P := by
        ext K; simp only [Set.mem_preimage, E, P, Set.mem_ofPred_eq, Function.comp_apply]
        have hTK : (T K).map Subtype.val = G * K.map Subtype.val * 1 := by
          rw [Matrix.mul_one]; rfl
        let e1 := (matrixVecCoker_mulLeftRight_equiv p β hβ hirr G Ginv (K.map Subtype.val) 1 1
          hGL hGR (Matrix.mul_one 1) Z).restrictScalars (Polynomial ℤ)
        have hGZ' : matrixVecCoker (G * K.map Subtype.val * 1) (G *ᵥ Z) ≃ₗ[Polynomial ℤ]
            (𝒪 ⧸ Ideal.span {(T K 1 0).1, (T K 1 1).1}) := by
          rw [← hTK, hGZ]
          exact (matrixVecCokerFin2UnitEquiv p β hβ hirr
            ((T K).map Subtype.val)).restrictScalars (Polynomial ℤ)
        rw [← quot_ideal_iso_fq_iff p β hβ hirr]
        exact ⟨fun ⟨e⟩ ↦ ⟨hGZ'.symm.trans (e1.trans e)⟩,
          fun ⟨e⟩ ↦ ⟨e1.symm.trans (hGZ'.trans e)⟩⟩
      rw [hpre, (hmpR.comp hmpT).measure_preimage hP_meas.nullMeasurableSet]
    · rw [ite_eq_right hZ]
      push Not at hZ
      have hemp : (fun K : Matrix (Fin 2) (Fin 2) ↥𝔪 ↦ (K, Z)) ⁻¹' E = ∅ := by
        ext K
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact matrixVecCoker_two_of_all_mem_maximal p β hβ hirr hZ
      rw [hemp, measure_empty]
  have hU_meas : MeasurableSet { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } := by
    have heq : { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } =
        (Set.univ.pi fun _ : Fin 2 ↦ (𝔪 : Set 𝒪))ᶜ := by
      ext Z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
        SetLike.mem_coe, forall_true_left, not_forall]
    rw [heq]; exact (MeasurableSet.univ_pi fun _ ↦ by
      simpa [pow_one] using
        (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet).compl
  have heme : ((rectMatrixMeasure (idealHaar 𝔪) 2 2).prod (vecMeasure (ringHaar 𝒪) 2)) E =
      ((idealHaar 𝔪).prod (idealHaar 𝔪)) P *
        vecMeasure (ringHaar 𝒪) 2 { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 } := by
    rw [Measure.prod_apply_symm hE_meas]
    have hfun : (fun Z : Fin 2 → 𝒪 ↦ rectMatrixMeasure (idealHaar 𝔪) 2 2 ((fun K ↦ (K, Z)) ⁻¹' E)) =
        Set.indicator { Z : Fin 2 → 𝒪 | ∃ i : Fin 2, Z i ∉ 𝔪 }
          (fun _ ↦ ((idealHaar 𝔪).prod (idealHaar 𝔪)) P) := by
      ext Z; rw [hsec Z, Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
    rw [hfun, lintegral_indicator hU_meas, lintegral_const, Measure.restrict_apply .univ,
      Set.univ_inter]
  rw [Measure.real, heme, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    idealPair_span_eq_maximal_prob, vecMeasure_two_exists_notMem_maximal]
  ring

end BoundedDimWalkProbs

end Papers.arxiv_2603_26932

end
