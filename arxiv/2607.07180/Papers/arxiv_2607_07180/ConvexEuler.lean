module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2607_07180.SchanuelIntegral

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Schanuel--Euler Characteristic of Convex Bodies and Relatively Open Convex Sets

Exact Schanuel integrability and Euler characteristic evaluations on compact convex bodies and
nonempty relatively open convex sets in `ℝ^n`, together with lattice non-integrability witnesses
(`arXiv:2607.07180`, Section 2, lines 243--251).

## Main declarations

- `isStdIntegrable_indicator_of_isCompact_convex`, `stdIntegral_indicator_of_isCompact_convex`,
  `isIntegrable_indicator_of_isCompact_convex`, `schanuelEulerChar_of_isCompact_convex`.
- `isStdIntegrable_indicator_of_relOpen_convex`, `stdIntegral_indicator_of_relOpen_convex`,
  `isIntegrable_indicator_of_relOpen_convex`, `schanuelEulerChar_of_relOpen_convex`,
  `schanuelEulerChar_of_isOpen_convex`.
- `not_isIntegrable_indicator_int_range`, `not_isIntegrable_indicator_intLattice`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 2,
lines 243--251).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 4: Convex Bodies and Relatively Open Convex Sets -/

section ConvexEvaluations
private lemma isCompact_convex_eq_Icc_real {C : Set ℝ} (hc : IsCompact C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) : C = Set.Icc (sInf C) (sSup C) :=
  Set.Subset.antisymm (fun _ hx ↦ ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩)
    (hcv.ordConnected.out (hc.sInf_mem hne) (hc.sSup_mem hne))
private lemma continuous_snoc_real {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ (Fin.snoc x t : Fin (n + 1) → ℝ)) :=
  continuous_pi fun i ↦ by cases i using Fin.lastCases with
    | cast j => simp only [Fin.snoc_castSucc]; exact continuous_const
    | last => simp only [Fin.snoc_last]; exact continuous_id
private lemma continuous_init_real (n : ℕ) :
    Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
  continuous_pi fun i ↦ continuous_apply i.castSucc
private def initLinearMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := Fin.init; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma indicator_comp_equivFun_symm {n : ℕ} (A : Set (Fin n → ℝ))
    (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    (A.indicator (fun _ ↦ (1 : ℝ)) ∘ v.equivFun.symm) =
      (v.equivFun '' A).indicator (fun _ ↦ (1 : ℝ)) := by
  ext y
  have hm : v.equivFun.symm y ∈ A ↔ y ∈ v.equivFun '' A :=
    ⟨fun hy ↦ ⟨_, hy, v.equivFun.apply_symm_apply y⟩, fun ⟨_, hz, he⟩ ↦ he ▸ by simpa using hz⟩
  by_cases hy : y ∈ v.equivFun '' A
  · rw [Function.comp_apply, Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy]
  · rw [Function.comp_apply, Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]
private lemma convex_fiber_snoc {n : ℕ} {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    (x : Fin n → ℝ) : Convex ℝ {t : ℝ | Fin.snoc x t ∈ C} := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
  have hmem := hC ht₁ ht₂ ha hb hab
  rwa [show a • Fin.snoc x t₁ + b • Fin.snoc x t₂ = Fin.snoc x (a * t₁ + b * t₂) from by
    ext i; cases i using Fin.lastCases with
    | cast j => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
                calc a * x j + b * x j = (a + b) * x j := by ring
                  _ = x j := by rw [hab, one_mul]
    | last => simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]] at hmem
private lemma fiber_nonempty_iff_mem_image_init {n : ℕ} (K : Set (Fin (n + 1) → ℝ))
    (x : Fin n → ℝ) : {t : ℝ | Fin.snoc x t ∈ K}.Nonempty ↔ x ∈ Fin.init '' K :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨Fin.snoc x t, ht, by simp⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y (Fin.last n), by subst h; simpa using hy⟩⟩
private lemma stepIntegral_empty_fiber {n : ℕ} (U : Set (Fin (n + 1) → ℝ)) {x : Fin n → ℝ}
    (hSne : ¬ {t : ℝ | Fin.snoc x t ∈ U}.Nonempty) :
    IsIntegrable1D (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
      stepIntegral (U.indicator (fun _ ↦ (1 : ℝ))) x = 0 := by
  rw [stepIntegral_apply, show (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
    ({t : ℝ | Fin.snoc x t ∈ U}).indicator (fun _ ↦ (1 : ℝ)) from rfl,
    Set.not_nonempty_iff_eq_empty.mp hSne, integral1D_indicator_empty]
  exact ⟨isIntegrable1D_indicator_empty, rfl⟩
private lemma stepIntegral_indicator_of_isCompact_convex {n : ℕ} {K : Set (Fin (n + 1) → ℝ)}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (x : Fin n → ℝ) :
    IsIntegrable1D (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
      stepIntegral (K.indicator (fun _ ↦ (1 : ℝ))) x =
        (Fin.init '' K).indicator (fun _ ↦ (1 : ℝ)) x := by
  let S : Set ℝ := {t : ℝ | Fin.snoc x t ∈ K}
  have hScomp : IsCompact S := (hKcomp.image (continuous_apply (Fin.last n))).of_isClosed_subset
    (hKcomp.isClosed.preimage (continuous_snoc_real x)) fun t ht ↦ ⟨Fin.snoc x t, ht, by simp⟩
  by_cases hSne : S.Nonempty
  · rw [stepIntegral_apply, show (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
      S.indicator (fun _ ↦ (1 : ℝ)) from rfl,
      isCompact_convex_eq_Icc_real hScomp (convex_fiber_snoc hKconv x) hSne]
    exact ⟨isIntegrable1D_indicator_Icc _ _, by rw [integral1D_indicator_Icc (csInf_le_csSup hSne
      hScomp.bddBelow hScomp.bddAbove), Set.indicator_of_mem
        ((fiber_nonempty_iff_mem_image_init K x).mp hSne)]⟩
  · obtain ⟨h1, h2⟩ := stepIntegral_empty_fiber K hSne
    rw [h2, Set.indicator_of_notMem (mt (fiber_nonempty_iff_mem_image_init K x).mpr hSne)]
    exact ⟨h1, rfl⟩
private lemma isCompact_convex_std_spec : ∀ {n : ℕ} (K : Set (Fin n → ℝ)),
    K.Nonempty → IsCompact K → Convex ℝ K →
    IsStdIntegrable (K.indicator (fun _ ↦ (1 : ℝ))) ∧
      stdIntegral (K.indicator (fun _ ↦ (1 : ℝ))) = 1
  | 0, _, ⟨x, hx⟩, _, _ => ⟨trivial, by simp [Subsingleton.elim (0 : Fin 0 → ℝ) x, hx]⟩
  | _ + 1, K, hKne, hKcomp, hKconv => by
    have hstep := fun x ↦ stepIntegral_indicator_of_isCompact_convex hKcomp hKconv x
    have hs : stepIntegral (K.indicator (fun _ ↦ (1 : ℝ))) =
        (Fin.init '' K).indicator (fun _ ↦ (1 : ℝ)) := funext fun x ↦ (hstep x).2
    have ih := isCompact_convex_std_spec (Fin.init '' K) (hKne.image Fin.init)
      (hKcomp.image (continuous_init_real _)) (hKconv.linear_image (initLinearMap _))
    exact ⟨(isStdIntegrable_succ _).mpr ⟨fun x ↦ (hstep x).1, hs ▸ ih.1⟩,
      by rw [stdIntegral_succ, hs, ih.2]⟩
/-- The indicator of a convex body `K ⊆ Fin n → ℝ` is standard-basis Schanuel integrable. -/
theorem isStdIntegrable_indicator_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    IsStdIntegrable (K.indicator (fun _ ↦ (1 : ℝ))) :=
  (isCompact_convex_std_spec K hKne hKcomp hKconv).1
/-- The iterated standard-basis Schanuel integral of the indicator of a convex body is `1`. -/
theorem stdIntegral_indicator_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    stdIntegral (K.indicator (fun _ ↦ (1 : ℝ))) = 1 :=
  (isCompact_convex_std_spec K hKne hKcomp hKconv).2
/-- The indicator of a convex body `K ⊆ Fin n → ℝ` is basis-independent Schanuel integrable. -/
theorem isIntegrable_indicator_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    IsIntegrable (K.indicator (fun _ ↦ (1 : ℝ))) := by
  have hImg : ∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (v.equivFun '' K).Nonempty ∧ IsCompact (v.equivFun '' K) ∧ Convex ℝ (v.equivFun '' K) :=
    fun v ↦ ⟨hKne.image v.equivFun, hKcomp.image (LinearMap.continuous_of_finiteDimensional
      v.equivFun.toLinearMap), hKconv.linear_image v.equivFun.toLinearMap⟩
  refine ⟨fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [isIntegrableWrt_def, indicator_comp_equivFun_symm]
    rcases hImg v with ⟨h1, h2, h3⟩; exact isStdIntegrable_indicator_of_isCompact_convex h1 h2 h3
  · rw [integralWrt_def, integralWrt_def, indicator_comp_equivFun_symm,
      indicator_comp_equivFun_symm]
    rcases hImg v with ⟨hv1, hv2, hv3⟩; rcases hImg w with ⟨hw1, hw2, hw3⟩
    rw [stdIntegral_indicator_of_isCompact_convex hv1 hv2 hv3,
      stdIntegral_indicator_of_isCompact_convex hw1 hw2 hw3]
/-- The Schanuel--Euler characteristic of any convex body `K ⊆ Fin n → ℝ` is `1`. -/
theorem schanuelEulerChar_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    schanuelEulerChar K = 1 := stdIntegral_indicator_of_isCompact_convex hKne hKcomp hKconv

/-! #### Nonempty Relatively Open Convex Sets -/
private lemma exists_lt_gt_in_isOpen_real {S : Set ℝ} (hSopen : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    ∃ a b, a < t ∧ t < b ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSopen t ht
  refine ⟨t - δ / 2, t + δ / 2, by linarith, by linarith, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  · rw [Metric.mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring,
      abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
private lemma isOpen_convex_nonempty_real_integrable {S : Set ℝ}
    (hSne : S.Nonempty) (hSopen : IsOpen S) (hSconv : Convex ℝ S) :
    IsIntegrable1D (S.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (S.indicator (fun _ ↦ (1 : ℝ))) = -1 := by
  have hord := hSconv.ordConnected
  by_cases hbb : BddBelow S <;> by_cases hba : BddAbove S
  · have hlt : sInf S < sSup S := by
      rcases hSne with ⟨t₀, ht₀⟩; obtain ⟨a, b, hat, htb, ha, hb⟩ :=
        exists_lt_gt_in_isOpen_real hSopen ht₀
      exact lt_of_le_of_lt (csInf_le hbb ha) (lt_of_lt_of_le (hat.trans htb) (le_csSup hba hb))
    rw [show S = Set.Ioo (sInf S) (sSup S) from by
      ext t; refine ⟨fun ht ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · obtain ⟨a, b, hat, htb, ha, hb⟩ := exists_lt_gt_in_isOpen_real hSopen ht
        exact ⟨lt_of_le_of_lt (csInf_le hbb ha) hat, lt_of_lt_of_le htb (le_csSup hba hb)⟩
      · obtain ⟨t₁, ht₁, h1'⟩ := exists_lt_of_csInf_lt hSne h1
        obtain ⟨t₂, ht₂, h2'⟩ := exists_lt_of_lt_csSup hSne h2
        exact hord.out ht₁ ht₂ ⟨h1'.le, h2'.le⟩]
    exact ⟨isIntegrable1D_indicator_Ioo _ _, integral1D_indicator_Ioo hlt⟩
  · rw [show S = Set.Ioi (sInf S) from by
      ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · obtain ⟨a, _, hat, _, ha, _⟩ := exists_lt_gt_in_isOpen_real hSopen ht
        exact lt_of_le_of_lt (csInf_le hbb ha) hat
      · obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_csInf_lt hSne ht
        obtain ⟨t₂, ht₂, h2⟩ := not_bddAbove_iff.mp hba t; exact hord.out ht₁ ht₂ ⟨h1.le, h2.le⟩]
    exact ⟨isIntegrable1D_indicator_Ioi _, integral1D_indicator_Ioi _⟩
  · rw [show S = Set.Iio (sSup S) from by
      ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · obtain ⟨_, b, _, htb, _, hb⟩ := exists_lt_gt_in_isOpen_real hSopen ht
        exact lt_of_lt_of_le htb (le_csSup hba hb)
      · obtain ⟨t₁, ht₁, h1⟩ := not_bddBelow_iff.mp hbb t
        obtain ⟨t₂, ht₂, h2⟩ := exists_lt_of_lt_csSup hSne ht
        exact hord.out ht₁ ht₂ ⟨h1.le, h2.le⟩]
    exact ⟨isIntegrable1D_indicator_Iio _, integral1D_indicator_Iio _⟩
  · rw [show S = Set.univ from by
      ext t; simp only [Set.mem_univ, iff_true]
      obtain ⟨t₁, ht₁, h1⟩ := not_bddBelow_iff.mp hbb t
      obtain ⟨t₂, ht₂, h2⟩ := not_bddAbove_iff.mp hba t; exact hord.out ht₁ ht₂ ⟨h1.le, h2.le⟩]
    exact ⟨isIntegrable1D_indicator_univ, integral1D_indicator_univ⟩
private lemma snoc_sub_eq_smul_single {n : ℕ} (x : Fin n → ℝ) (s t : ℝ) :
    Fin.snoc x s - Fin.snoc x t = (s - t) • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) := by
  ext i; cases i using Fin.lastCases <;> simp [Fin.ne_of_lt]
private lemma mem_ker_initLinearMap_iff {n : ℕ} (v : Fin (n + 1) → ℝ) :
    v ∈ LinearMap.ker (initLinearMap n) ↔
      v = v (Fin.last n) • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · change Fin.init v = 0 at hv; ext i; cases i using Fin.lastCases with
    | cast j => simpa [Fin.init] using congrFun hv j | last => simp
  · rw [LinearMap.mem_ker, hv]; ext j
    change (v (Fin.last n) • Pi.single (Fin.last n) 1) j.castSucc = 0; simp [Fin.castSucc_ne_last]
private lemma affineSpan_image_init {n : ℕ} (U : Set (Fin (n + 1) → ℝ)) :
    affineSpan ℝ (Fin.init '' U) = (affineSpan ℝ U).map (initLinearMap n).toAffineMap := by
  rw [show Fin.init '' U = (initLinearMap n).toAffineMap '' U from rfl, AffineSubspace.map_span]
private lemma relOpen_step_of_mem_direction {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin (n + 1) → ℝ) ⁻¹' U))
    (heLast : (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) ∈ (affineSpan ℝ U).direction) :
    IsOpen ((Subtype.val : affineSpan ℝ (Fin.init '' U) → Fin n → ℝ) ⁻¹' (Fin.init '' U)) ∧
      (∀ x : Fin n → ℝ, IsIntegrable1D (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
        stepIntegral (U.indicator (fun _ ↦ (1 : ℝ))) x =
          -((Fin.init '' U).indicator (fun _ ↦ (1 : ℝ)) x)) ∧
      Module.finrank ℝ (affineSpan ℝ (Fin.init '' U)).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ U).direction := by
  let A := affineSpan ℝ U; let A' := affineSpan ℝ (Fin.init '' U)
  let eLast : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  have hA'eq : A' = A.map (initLinearMap n).toAffineMap := affineSpan_image_init U
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hUopen
  have hVA : ∀ z ∈ A, z ∈ V ↔ z ∈ U := fun z hz ↦ by simpa using Set.ext_iff.mp hVeq ⟨z, hz⟩
  have hopen' : IsOpen ((Subtype.val : A' → Fin n → ℝ) ⁻¹' (Fin.init '' U)) := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨x', hx'⟩ ⟨x, hxU, rfl⟩
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hVopen x
      ((hVA x (subset_affineSpan ℝ U hxU)).mpr hxU)
    refine ⟨(Subtype.val : A' → Fin n → ℝ) ⁻¹' Metric.ball (Fin.init x) r, ?_,
      Metric.isOpen_ball.preimage continuous_subtype_val, by simp [hrpos]⟩
    rintro ⟨y', hy'A'⟩ hy'ball; obtain ⟨z, hzA, hzy'⟩ := AffineSubspace.mem_map.mp (hA'eq ▸ hy'A')
    let z' : Fin (n + 1) → ℝ := Fin.snoc (Fin.init z) (x (Fin.last n))
    have hz'A : z' ∈ A := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hzA, show z' -ᵥ z =
        (x (Fin.last n) - z (Fin.last n)) • eLast from by ext i; cases i using Fin.lastCases with
        | cast j => simp [z', eLast, Fin.init, Fin.castSucc_ne_last] | last => simp [z', eLast]]
      exact A.direction.smul_mem _ heLast
    have hz'ball : z' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hrpos]
      rw [Set.mem_preimage, Metric.mem_ball, dist_pi_lt_iff hrpos] at hy'ball
      intro i; cases i using Fin.lastCases with
      | cast j => have hzj : z j.castSucc = y' j := congrFun hzy' j
                  simpa [z', Fin.init, hzj] using hy'ball j
      | last => simpa [z'] using hrpos
    exact ⟨z', (hVA z' hz'A).mp (hrball hz'ball), (Fin.init_snoc _ _).trans hzy'⟩
  refine ⟨hopen', fun x ↦ ?_, ?_⟩
  · by_cases hSne : {t : ℝ | Fin.snoc x t ∈ U}.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hSne
      have hSV : {t : ℝ | Fin.snoc x t ∈ U} = (fun s : ℝ ↦ Fin.snoc x s) ⁻¹' V := by
        ext s; refine (hVA (Fin.snoc x s) ?_).symm
        rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ U ht₀),
          vsub_eq_sub, snoc_sub_eq_smul_single]; exact A.direction.smul_mem _ heLast
      obtain ⟨hI1, hIeq⟩ := isOpen_convex_nonempty_real_integrable ⟨t₀, ht₀⟩
        (hSV ▸ hVopen.preimage (continuous_snoc_real x)) (convex_fiber_snoc hUconv x)
      rw [stepIntegral_apply, show (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
        ({t : ℝ | Fin.snoc x t ∈ U}).indicator (fun _ ↦ (1 : ℝ)) from rfl, hIeq,
        Set.indicator_of_mem ((fiber_nonempty_iff_mem_image_init U x).mp ⟨t₀, ht₀⟩)]
      exact ⟨hI1, rfl⟩
    · obtain ⟨h1, h2⟩ := stepIntegral_empty_fiber U hSne
      rw [h2, Set.indicator_of_notMem (mt (fiber_nonempty_iff_mem_image_init U x).mpr hSne)]
      exact ⟨h1, by ring⟩
  · let f : A.direction →ₗ[ℝ] (Fin n → ℝ) := (initLinearMap n).comp A.direction.subtype
    have hrange : LinearMap.range f = A'.direction := by
      rw [show A'.direction = A.direction.map (initLinearMap n) from by
        rw [hA'eq, AffineSubspace.map_direction]; rfl]
      ext y; simp [f, Submodule.mem_map]
    have hker : LinearMap.ker f = Submodule.span ℝ {⟨eLast, heLast⟩} := by
      ext ⟨v, hv⟩; simp only [LinearMap.mem_ker, LinearMap.coe_comp, Submodule.coe_subtype,
        Function.comp_apply, f, Submodule.mem_span_singleton]
      change v ∈ LinearMap.ker (initLinearMap n) ↔ _; rw [mem_ker_initLinearMap_iff]
      refine ⟨fun h ↦ ⟨v (Fin.last n), Subtype.ext (by simpa [eLast] using h.symm)⟩,
        fun ⟨c, hc⟩ ↦ ?_⟩
      have hvc : v = c • eLast := congrArg Subtype.val hc.symm
      rw [show v (Fin.last n) = c from by simpa [eLast] using congrFun hvc (Fin.last n)]; exact hvc
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_span_singleton fun h0 ↦ by
      have := congrFun (congrArg Subtype.val h0) (Fin.last n); simp [eLast] at this] at hrk
    exact hrk
private lemma relOpen_step_of_not_mem_direction {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUne : U.Nonempty) (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin (n + 1) → ℝ) ⁻¹' U))
    (heLast : (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) ∉ (affineSpan ℝ U).direction) :
    IsOpen ((Subtype.val : affineSpan ℝ (Fin.init '' U) → Fin n → ℝ) ⁻¹' (Fin.init '' U)) ∧
      (∀ x : Fin n → ℝ, IsIntegrable1D (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
        stepIntegral (U.indicator (fun _ ↦ (1 : ℝ))) x =
          (Fin.init '' U).indicator (fun _ ↦ (1 : ℝ)) x) ∧
      Module.finrank ℝ (affineSpan ℝ (Fin.init '' U)).direction =
        Module.finrank ℝ (affineSpan ℝ U).direction := by
  let A := affineSpan ℝ U; let A' := affineSpan ℝ (Fin.init '' U)
  let eLast : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  have hA'eq : A' = A.map (initLinearMap n).toAffineMap := affineSpan_image_init U
  have hdir : A'.direction = A.direction.map (initLinearMap n) := by
    rw [hA'eq, AffineSubspace.map_direction]; rfl
  have hinj_dir : ∀ v ∈ A.direction, Fin.init v = 0 → v = 0 := fun v hv hi ↦ by
    have hvker := (mem_ker_initLinearMap_iff v).mp hi
    by_cases hlast : v (Fin.last n) = 0
    · rw [hvker, hlast, zero_smul]
    · exfalso; apply heLast; have hsm : (v (Fin.last n))⁻¹ • v = eLast := by
        nth_rw 2 [hvker]; rw [smul_smul, inv_mul_cancel₀ hlast, one_smul]
      change eLast ∈ A.direction; rw [← hsm]; exact A.direction.smul_mem _ hv
  have hinj_A : ∀ {x y : Fin (n + 1) → ℝ}, x ∈ A → y ∈ A → Fin.init x = Fin.init y → x = y := by
    intro x y hx hy hxy; refine sub_eq_zero.mp (hinj_dir (x - y)
      (by rw [← vsub_eq_sub]; exact A.vsub_mem_direction hx hy) ?_)
    ext j; exact sub_eq_zero.mpr (congrFun hxy j)
  let φL : A.direction →ₗ[ℝ] A'.direction :=
    ((initLinearMap n).comp A.direction.subtype).codRestrict A'.direction fun v ↦
      hdir ▸ Submodule.mem_map_of_mem v.2
  have hbij : Function.Bijective φL := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ Subtype.ext ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · refine sub_eq_zero.mp (hinj_dir (v₁ - v₂) (A.direction.sub_mem hv₁ hv₂) ?_)
      ext j; exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val heq) j)
    · rw [hdir] at hw; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩
  let eL : A.direction ≃ₗ[ℝ] A'.direction := LinearEquiv.ofBijective φL hbij
  obtain ⟨p₀, hp₀U⟩ := hUne; have hp₀A := subset_affineSpan ℝ U hp₀U
  have hp₀'A' := subset_affineSpan ℝ (Fin.init '' U) ⟨p₀, hp₀U, rfl⟩
  let d : A' → A'.direction := fun y' ↦ ⟨(y' : Fin n → ℝ) - Fin.init p₀,
    by rw [← vsub_eq_sub]; exact A'.vsub_mem_direction y'.2 hp₀'A'⟩
  let g : A' → A := fun y' ↦ ⟨p₀ + (eL.symm (d y') : Fin (n + 1) → ℝ), by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀A, vsub_eq_sub, add_sub_cancel_left]
    exact (eL.symm (d y')).2⟩
  have hg_cont : Continuous g := Continuous.subtype_mk (continuous_const.add
    (continuous_subtype_val.comp ((LinearMap.continuous_of_finiteDimensional
      eL.symm.toLinearMap).comp (Continuous.subtype_mk
        (continuous_subtype_val.sub continuous_const) _)))) _
  have hg_init : ∀ y' : A', Fin.init (g y' : Fin (n + 1) → ℝ) = (y' : Fin n → ℝ) := fun y' ↦ by
    have hinit_e : Fin.init (eL.symm (d y') : Fin (n + 1) → ℝ) = (y' : Fin n → ℝ) - Fin.init p₀ :=
      by ext j; exact congrFun (congrArg Subtype.val (eL.apply_symm_apply (d y'))) j
    change Fin.init (p₀ + (eL.symm (d y') : Fin (n + 1) → ℝ)) = _
    rw [show Fin.init (p₀ + (eL.symm (d y') : Fin (n + 1) → ℝ)) =
      Fin.init p₀ + Fin.init (eL.symm (d y') : Fin (n + 1) → ℝ) from rfl, hinit_e, add_sub_cancel]
  have hpre : ((Subtype.val : A' → Fin n → ℝ) ⁻¹' (Fin.init '' U)) =
      g ⁻¹' ((Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' U) := by
    ext y'; simp only [Set.mem_preimage]; exact ⟨fun ⟨u, huU, huinit⟩ ↦
      hinj_A (g y').2 (subset_affineSpan ℝ U huU) (by rw [hg_init y', huinit]) ▸ huU,
      fun hgy' ↦ ⟨_, hgy', hg_init y'⟩⟩
  refine ⟨hpre ▸ hUopen.preimage hg_cont, fun x ↦ ?_, eL.finrank_eq.symm⟩
  by_cases hSne : {t : ℝ | Fin.snoc x t ∈ U}.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hSne
    have hSsing : {t : ℝ | Fin.snoc x t ∈ U} = {t₀} := by
      ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ ht₀⟩
      have heq := hinj_A (subset_affineSpan ℝ U ht) (subset_affineSpan ℝ U ht₀) (by simp)
      simpa using congrFun heq (Fin.last n)
    rw [stepIntegral_apply, show (fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
      ({t : ℝ | Fin.snoc x t ∈ U}).indicator (fun _ ↦ (1 : ℝ)) from rfl, hSsing,
      Set.indicator_of_mem ((fiber_nonempty_iff_mem_image_init U x).mp ⟨t₀, ht₀⟩)]
    exact ⟨isIntegrable1D_indicator_singleton t₀, integral1D_indicator_singleton t₀⟩
  · obtain ⟨h1, h2⟩ := stepIntegral_empty_fiber U hSne
    rw [h2, Set.indicator_of_notMem (mt (fiber_nonempty_iff_mem_image_init U x).mpr hSne)]
    exact ⟨h1, rfl⟩
private lemma relOpen_convex_std_spec : ∀ {n : ℕ} (U : Set (Fin n → ℝ)),
    U.Nonempty → Convex ℝ U → IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U) →
    IsStdIntegrable (U.indicator (fun _ ↦ (1 : ℝ))) ∧
      stdIntegral (U.indicator (fun _ ↦ (1 : ℝ))) =
        (-1 : ℝ) ^ Module.finrank ℝ (affineSpan ℝ U).direction
  | 0, U, ⟨x, hx⟩, _, _ => ⟨trivial, by
      rw [Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ ⊥), pow_zero, stdIntegral_zero,
        Set.indicator_of_mem (by simpa [Subsingleton.elim (0 : Fin 0 → ℝ) x] using hx)]⟩
  | m + 1, U, hUne, hUconv, hUopen => by
    by_cases he : (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℝ) ∈ (affineSpan ℝ U).direction
    · obtain ⟨hopen', hstep, hdim⟩ := relOpen_step_of_mem_direction hUconv hUopen he
      have hs : stepIntegral (U.indicator (fun _ ↦ (1 : ℝ))) =
          fun x ↦ -((Fin.init '' U).indicator (fun _ ↦ (1 : ℝ)) x) := funext fun x ↦ (hstep x).2
      have ih := relOpen_convex_std_spec (Fin.init '' U) (hUne.image Fin.init)
        (hUconv.linear_image (initLinearMap m)) hopen'
      exact ⟨(isStdIntegrable_succ _).mpr ⟨fun x ↦ (hstep x).1, hs ▸ ih.1.neg⟩, by
        rw [stdIntegral_succ, hs, stdIntegral_neg ih.1, ih.2, ← hdim, pow_succ]; ring⟩
    · obtain ⟨hopen', hstep, hdim⟩ := relOpen_step_of_not_mem_direction hUne hUopen he
      have hs : stepIntegral (U.indicator (fun _ ↦ (1 : ℝ))) =
          (Fin.init '' U).indicator (fun _ ↦ (1 : ℝ)) := funext fun x ↦ (hstep x).2
      have ih := relOpen_convex_std_spec (Fin.init '' U) (hUne.image Fin.init)
        (hUconv.linear_image (initLinearMap m)) hopen'
      exact ⟨(isStdIntegrable_succ _).mpr ⟨fun x ↦ (hstep x).1, hs ▸ ih.1⟩, by
        rw [stdIntegral_succ, hs, ih.2, hdim]⟩
/-- The indicator of a nonempty relatively open convex set `U ⊆ Fin n → ℝ` is
standard-basis Schanuel integrable. -/
theorem isStdIntegrable_indicator_of_relOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U)) :
    IsStdIntegrable (U.indicator (fun _ ↦ (1 : ℝ))) :=
  (relOpen_convex_std_spec U hUne hUconv hUopen).1
/-- The iterated standard-basis Schanuel integral of the indicator of a nonempty relatively open
convex set `U` is `(-1) ^ dim U`. -/
theorem stdIntegral_indicator_of_relOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U)) :
    stdIntegral (U.indicator (fun _ ↦ (1 : ℝ))) =
      (-1 : ℝ) ^ Module.finrank ℝ (affineSpan ℝ U).direction :=
  (relOpen_convex_std_spec U hUne hUconv hUopen).2
private lemma linearEquiv_image_relOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U)) :
    (e '' U).Nonempty ∧ Convex ℝ (e '' U) ∧
      IsOpen ((Subtype.val : affineSpan ℝ (e '' U) → Fin n → ℝ) ⁻¹' (e '' U)) ∧
      Module.finrank ℝ (affineSpan ℝ (e '' U)).direction =
        Module.finrank ℝ (affineSpan ℝ U).direction := by
  let A := affineSpan ℝ U; let A' := affineSpan ℝ (e '' U)
  have hA'eq : A' = A.map e.toLinearMap.toAffineMap := by
    change affineSpan ℝ (e '' U) = A.map e.toLinearMap.toAffineMap
    rw [show (e '' U) = e.toLinearMap.toAffineMap '' U from rfl, AffineSubspace.map_span]
  have hdir : A'.direction = A.direction.map e.toLinearMap := by
    rw [hA'eq, AffineSubspace.map_direction]; rfl
  let eDir : A.direction ≃ₗ[ℝ] A'.direction :=
    { toFun := fun v ↦ ⟨e v.1, by rw [hdir]; exact Submodule.mem_map_of_mem v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        let z := w.1; have hz : z ∈ A'.direction := w.2; rw [hdir] at hz
        rcases Submodule.mem_map.mp hz with ⟨v, hv, hve⟩
        change e.symm z ∈ A.direction; rwa [e.symm_apply_eq.mpr hve.symm]⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun v₁ v₂ ↦ Subtype.ext (e.map_add v₁.1 v₂.1)
      map_smul' := fun c v ↦ Subtype.ext (e.map_smul c v.1) }
  let invMap : A' → A := fun y' ↦ ⟨e.symm y'.1, by
    let z := y'.1; have hz : z ∈ A' := y'.2; rw [hA'eq] at hz
    rcases AffineSubspace.mem_map.mp hz with ⟨x, hx, hxe⟩
    change e.symm z ∈ A; rwa [e.symm_apply_eq.mpr hxe.symm]⟩
  have hcont : Continuous invMap := Continuous.subtype_mk
    ((LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap).comp continuous_subtype_val) _
  have hpre : ((Subtype.val : A' → Fin n → ℝ) ⁻¹' (e '' U)) =
      invMap ⁻¹' ((Subtype.val : A → Fin n → ℝ) ⁻¹' U) := by
    ext y'; simp only [Set.mem_preimage, invMap]
    exact ⟨fun ⟨_, hxU, hxe⟩ ↦ (e.symm_apply_eq.mpr hxe.symm) ▸ hxU,
      fun hy' ↦ ⟨e.symm y'.1, hy', e.apply_symm_apply y'.1⟩⟩
  exact ⟨hUne.image e, hUconv.linear_image e.toLinearMap, hpre ▸ hUopen.preimage hcont,
    eDir.finrank_eq.symm⟩
/-- The indicator of a nonempty relatively open convex set `U ⊆ Fin n → ℝ` is basis-independent
Schanuel integrable. -/
theorem isIntegrable_indicator_of_relOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U)) :
    IsIntegrable (U.indicator (fun _ ↦ (1 : ℝ))) := by
  refine ⟨fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [isIntegrableWrt_def, indicator_comp_equivFun_symm]
    obtain ⟨h1, h2, h3, _⟩ := linearEquiv_image_relOpen_convex v.equivFun hUne hUconv hUopen
    exact isStdIntegrable_indicator_of_relOpen_convex h1 h2 h3
  · rw [integralWrt_def, integralWrt_def, indicator_comp_equivFun_symm,
      indicator_comp_equivFun_symm]
    obtain ⟨hv1, hv2, hv3, hv4⟩ := linearEquiv_image_relOpen_convex v.equivFun hUne hUconv hUopen
    obtain ⟨hw1, hw2, hw3, hw4⟩ := linearEquiv_image_relOpen_convex w.equivFun hUne hUconv hUopen
    rw [stdIntegral_indicator_of_relOpen_convex hv1 hv2 hv3,
      stdIntegral_indicator_of_relOpen_convex hw1 hw2 hw3, hv4, hw4]
/-- The Schanuel--Euler characteristic of a nonempty relatively open convex set `U ⊆ Fin n → ℝ`
is `(-1) ^ dim U`. -/
theorem schanuelEulerChar_of_relOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hUopen : IsOpen ((Subtype.val : affineSpan ℝ U → Fin n → ℝ) ⁻¹' U)) :
    schanuelEulerChar U = (-1 : ℝ) ^ Module.finrank ℝ (affineSpan ℝ U).direction :=
  stdIntegral_indicator_of_relOpen_convex hUne hUconv hUopen
/-- The Schanuel--Euler characteristic of a nonempty open convex set `U ⊆ Fin n → ℝ` is
`(-1) ^ n`. -/
theorem schanuelEulerChar_of_isOpen_convex {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUne : U.Nonempty) (hUconv : Convex ℝ U) (hUopen : IsOpen U) :
    schanuelEulerChar U = (-1 : ℝ) ^ n := by
  rw [schanuelEulerChar_of_relOpen_convex hUne hUconv (hUopen.preimage continuous_subtype_val),
    hUopen.affineSpan_eq_top hUne, AffineSubspace.direction_top, finrank_top,
    Module.finrank_fin_fun]
private lemma not_isIntegrable1D_of_int_range_iff {α : Type*} {S : Set α} {g : ℝ → α}
    (hf : IsIntegrable1D (fun t ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g t)))
    (hm : ∀ t, t ∈ Set.range ((↑) : ℤ → ℝ) ↔ g t ∈ S) : False :=
  not_isIntegrable1D_indicator_int_range (by
    rwa [show (Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℝ)) =
      fun t ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g t) from funext fun t ↦ by
        by_cases ht : t ∈ Set.range ((↑) : ℤ → ℝ)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hm t).mp ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt (hm t).mpr ht)]])
/-- Negative witness: the indicator of the integer range in `Fin 1 → ℝ` is not Schanuel
integrable. -/
theorem not_isIntegrable_indicator_int_range : ¬ IsIntegrable
    ((Set.range (fun k : ℤ ↦ fun _ : Fin 1 ↦ (k : ℝ))).indicator (fun _ ↦ (1 : ℝ))) := fun hf ↦
  not_isIntegrable1D_of_int_range_iff ((isStdIntegrable_fin_one_iff _).mp hf.isStdIntegrable)
    fun _ ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ rfl⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrFun hk 0⟩⟩
/-- Negative witness: the indicator of `ℤ^(n+1) ⊆ ℝ^(n+1)` is not Schanuel integrable. -/
theorem not_isIntegrable_indicator_intLattice (n : ℕ) : ¬ IsIntegrable
    ((Set.range (fun k : Fin (n + 1) → ℤ ↦ fun i ↦ (k i : ℝ))).indicator (fun _ ↦ (1 : ℝ))) :=
  fun hf ↦ not_isIntegrable1D_of_int_range_iff
    (((isStdIntegrable_succ _).mp hf.isStdIntegrable).1 0) fun _ ↦
      ⟨fun ⟨m, hm⟩ ↦ ⟨Fin.snoc 0 m, by ext i; cases i using Fin.lastCases <;> simp [hm]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k (Fin.last n), by simpa using congrFun hk (Fin.last n)⟩⟩
end ConvexEvaluations

end Papers.arxiv_2607_07180
