module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.PolarVolume

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Module
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Near-Polarity Measure Bound `M_K(1 - τ) ≤ C(d, γ) τ^{(d+3)/2}`

This module proves the optimal `2d`-dimensional volume bound on the near-polarity set
`S_τ = { (x, η) ∈ K × K° | ⟪η, x⟫ ≥ 1 - τ }` for any `γ`-canonical convex body `K ⊆ ℝᵈ`
(`d ≥ 1`, `0 < τ ≤ 1/8`), using only elementary orthonormal-basis box estimates, two-sided
ray-separation bounds, and polar integration
(`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`).

## Main definitions

* `Papers.arxiv_2607_28885.nearPolaritySet`
* `Papers.arxiv_2607_28885.nearPolarityConst`

## Main results

* `Papers.arxiv_2607_28885.volume_nearPolaritySet_le`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace

/-- The near-polarity region `S_τ = { (x, η) ∈ K × K° | ⟪η, x⟫ ≥ 1 - τ }`. -/
def nearPolaritySet {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  { p | p.1 ∈ (K : Set _) ∧ p.2 ∈ polarBody (K : Set _) ∧ 1 - τ ≤ inner ℝ p.2 p.1 }

theorem mem_nearPolaritySet_iff {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ nearPolaritySet K τ ↔
      p.1 ∈ (K : Set _) ∧ p.2 ∈ polarBody (K : Set _) ∧ 1 - τ ≤ inner ℝ p.2 p.1 := by
  rfl

theorem isClosed_nearPolaritySet {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    IsClosed (nearPolaritySet K τ) := by
  have heq : nearPolaritySet K τ =
      (Prod.fst ⁻¹' (K : Set _)) ∩ (Prod.snd ⁻¹' polarBody (K : Set _)) ∩
        { p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | 1 - τ ≤ inner ℝ p.2 p.1 } := by
    ext p; simp [nearPolaritySet, and_assoc]
  rw [heq]
  exact ((K.isCompact.isClosed.preimage continuous_fst).inter
    ((isClosed_polarBody _).preimage continuous_snd)).inter
    (isClosed_le continuous_const (continuous_snd.inner continuous_fst))

private theorem nearPolarity_point_bounds {d : ℕ} {γ τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hτ : τ ≤ 1 / 8) {x η : EuclideanSpace ℝ (Fin d)}
    (hmem : (x, η) ∈ nearPolaritySet K τ) :
    ‖x‖ ≤ 1 / 2 ∧ ‖η‖ ≤ 2 / γ ∧ 7 / 8 ≤ inner ℝ η x ∧
      7 / 4 ≤ ‖η‖ ∧ 7 * γ / 16 ≤ ‖x‖ ∧
      1 ≤ ‖x + η‖ ∧ ‖x + η‖ ≤ 1 / 2 + 2 / γ := by
  rcases hmem with ⟨hxK, hηK, hinner⟩
  have hx_le : ‖x‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hK.subset_closedBall hxK
  have hη_le : ‖η‖ ≤ 2 / γ := by
    have hpol := polarBody_anti hK.closedBall_subset hηK
    rw [polarBody_closedBall (half_pos hK.γ_pos), Metric.mem_closedBall, dist_zero_right] at hpol
    have heq : (γ / 2)⁻¹ = 2 / γ := by field_simp [hK.γ_pos.ne']
    rwa [heq] at hpol
  have hin78 : 7 / 8 ≤ inner ℝ η x := by linarith
  have hcs : 7 / 8 ≤ ‖η‖ * ‖x‖ := hin78.trans (real_inner_le_norm η x)
  have hη_ge : 7 / 4 ≤ ‖η‖ := by nlinarith [norm_nonneg η, norm_nonneg x]
  have hx_ge : 7 * γ / 16 ≤ ‖x‖ := by
    have hγ := hK.γ_pos
    have h1 : 7 / 8 ≤ (2 / γ) * ‖x‖ := hcs.trans (mul_le_mul_of_nonneg_right hη_le (norm_nonneg x))
    have h2 : (7 / 8 : ℝ) * γ ≤ 2 * ‖x‖ := by
      have := mul_le_mul_of_nonneg_right h1 hγ.le
      have heq : 2 / γ * ‖x‖ * γ = 2 * ‖x‖ := by field_simp [hγ.ne']
      linarith
    linarith
  have hu_ge : 1 ≤ ‖x + η‖ := by
    have htri : ‖η‖ ≤ ‖x + η‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + η) x
    linarith
  have hu_le : ‖x + η‖ ≤ 1 / 2 + 2 / γ := (norm_add_le x η).trans (by linarith)
  exact ⟨hx_le, hη_le, hin78, hη_ge, hx_ge, hu_ge, hu_le⟩

/-- Volume bound on a box in an orthonormal basis: if every `h ∈ S` has `|⟪b i, h⟫| ≤ side i`,
then `volume S ≤ ∏ i, ENNReal.ofReal (2 * side i)`. -/
private theorem volume_le_of_orthonormalBasis_box {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} {side : Fin d → ℝ}
    (hside : ∀ i, 0 ≤ side i)
    (hS : ∀ h ∈ S, ∀ i : Fin d, |inner ℝ (b i) h| ≤ side i) :
    volume S ≤ ENNReal.ofReal (∏ i : Fin d, (2 * side i)) := by
  let box : Set (Fin d → ℝ) := Set.univ.pi (fun i => Metric.closedBall (0 : ℝ) (side i))
  have hsub : (WithLp.ofLp ∘ b.repr) '' S ⊆ box := by
    rintro _ ⟨h, hh, rfl⟩ i _
    simp only [Function.comp_apply, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hcoord : (b.repr h).ofLp i = inner ℝ (b i) h := b.repr_apply_apply h i
    rw [hcoord]
    exact hS h hh i
  have hmp1 : MeasurePreserving b.repr volume volume := b.repr.measurePreserving
  have hmp2 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hmp : MeasurePreserving (WithLp.ofLp ∘ b.repr) volume volume := hmp2.comp hmp1
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hsub_pre : S ⊆ (WithLp.ofLp ∘ b.repr) ⁻¹' box := fun h hh => hsub ⟨h, hh, rfl⟩
  calc volume S
      ≤ volume ((WithLp.ofLp ∘ b.repr) ⁻¹' box) := measure_mono hsub_pre
    _ = volume box := hmp.measure_preimage hbox_meas.nullMeasurableSet
    _ = ∏ i : Fin d, volume (Metric.closedBall (0 : ℝ) (side i)) :=
          MeasureTheory.volume_pi_pi _
    _ = ∏ i : Fin d, ENNReal.ofReal (2 * side i) := by
          refine Finset.prod_congr rfl fun i _ => Real.volume_closedBall 0 (side i)
    _ = ENNReal.ofReal (∏ i : Fin d, (2 * side i)) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [hside i]).symm

/-- Fiber volume bounds (general and orthogonal-component versions) for
`U_τ(u) = { x | (x, u - x) ∈ nearPolaritySet K τ }`. -/
private theorem fiber_volume_bounds {d : ℕ} (hd : 1 ≤ d) {γ τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) {u x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : (x₀, u - x₀) ∈ nearPolaritySet K τ) :
    let η₀ := u - x₀
    let c₀ := inner ℝ η₀ x₀ / ‖x₀‖ ^ 2
    let η₀_perp := η₀ - c₀ • x₀
    volume { x | (x, u - x) ∈ nearPolaritySet K τ } ≤
      ENNReal.ofReal ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1)) ∧
    (η₀_perp ≠ 0 →
      volume { x | (x, u - x) ∈ nearPolaritySet K τ } ≤
        ENNReal.ofReal ((10 / γ) * τ * ((28 / γ ^ 2) * τ / ‖η₀_perp‖) *
          (2 * Real.sqrt (2 * τ)) ^ (d - 2))) := by
  intro η₀ c₀ η₀_perp
  have hγ := hK.γ_pos
  have hγ1 := hK.γ_le_one
  obtain ⟨hx₀_le, hη₀_le, hin0, _, hx₀_ge, _, _⟩ := nearPolarity_point_bounds hK hτ hx₀
  have hx₀_pos : 0 < ‖x₀‖ := lt_of_lt_of_le (by positivity) hx₀_ge
  set U : Set (EuclideanSpace ℝ (Fin d)) := { x | (x, u - x) ∈ nearPolaritySet K τ }
  set U0 : Set (EuclideanSpace ℝ (Fin d)) := (fun x => x - x₀) '' U
  have hvol_eq : volume U = volume U0 := by
    have hpre : U0 = (fun h => x₀ + h) ⁻¹' U := by
      ext h; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hh; exact ⟨x₀ + h, hh, by simp⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hshift_bounds : ∀ h ∈ U0,
      ‖h‖ ≤ Real.sqrt (2 * τ) ∧ |inner ℝ x₀ h| ≤ 2 * τ ∧
        |inner ℝ η₀_perp h| ≤ (14 / γ ^ 2) * τ := by
    rintro _ ⟨x, hx, rfl⟩
    set h := x - x₀
    set η := u - x
    have hη_sub : η - η₀ = -h := by dsimp [η, η₀, h]; abel
    have hη₀x : inner ℝ η₀ x ≤ 1 := (mem_polarBody_iff.1 hx₀.2.1) x hx.1
    have hηx₀ : inner ℝ η x₀ ≤ 1 := (mem_polarBody_iff.1 hx.2.1) x₀ hx₀.1
    have hηx : 1 - τ ≤ inner ℝ η x := hx.2.2
    have hη₀x₀ : 1 - τ ≤ inner ℝ η₀ x₀ := hx₀.2.2
    have hη₀x₀_le : inner ℝ η₀ x₀ ≤ 1 := (mem_polarBody_iff.1 hx₀.2.1) x₀ hx₀.1
    have h1 : inner ℝ η₀ h ≤ τ := by
      have : inner ℝ η₀ h = inner ℝ η₀ x - inner ℝ η₀ x₀ := by dsimp [h]; rw [inner_sub_right]
      linarith
    have h2 : -inner ℝ x₀ h ≤ τ := by
      have : -inner ℝ x₀ h = inner ℝ η x₀ - inner ℝ η₀ x₀ := by
        rw [real_inner_comm h x₀, ← inner_neg_left, ← hη_sub, inner_sub_left]
      linarith
    have hnorm_sq : ‖h‖ ^ 2 ≤ 2 * τ := by
      have heq : -(‖h‖ ^ 2) = inner ℝ (η - η₀) (x - x₀) := by
        rw [hη_sub, inner_neg_left, real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right] at heq
      linarith
    have hnorm : ‖h‖ ≤ Real.sqrt (2 * τ) := by
      rw [Real.le_sqrt (norm_nonneg h) (by positivity)]
      exact hnorm_sq
    have hdiff : inner ℝ x₀ h - inner ℝ η₀ h ≤ τ := by
      have heq : inner ℝ η x =
          inner ℝ η₀ x₀ + inner ℝ η₀ h - inner ℝ x₀ h - ‖h‖ ^ 2 := by
        have hηe : η = η₀ - h := by dsimp [η, η₀, h]; abel
        have hxe : x = x₀ + h := by dsimp [h]; abel
        rw [hηe, hxe, inner_sub_left, inner_add_right, inner_add_right,
          real_inner_comm h x₀, real_inner_self_eq_norm_sq]
        ring
      have := sq_nonneg ‖h‖
      linarith
    have habs_x₀ : |inner ℝ x₀ h| ≤ 2 * τ := abs_le.2 ⟨by linarith, by linarith⟩
    have habs_η₀ : |inner ℝ η₀ h| ≤ 2 * τ := abs_le.2 ⟨by linarith, by linarith⟩
    have hc₀_pos : 0 ≤ c₀ := div_nonneg (by linarith) (sq_nonneg _)
    have hc₀_le : c₀ ≤ 6 / γ ^ 2 := by
      dsimp [c₀]
      have hden_ge : (7 * γ / 16) ^ 2 ≤ ‖x₀‖ ^ 2 := by nlinarith
      have hden_pos : 0 < (7 * γ / 16) ^ 2 := by positivity
      calc inner ℝ η₀ x₀ / ‖x₀‖ ^ 2
          ≤ 1 / (7 * γ / 16) ^ 2 := div_le_div₀ zero_le_one hη₀x₀_le hden_pos hden_ge
        _ ≤ 6 / γ ^ 2 := by
            rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hγ)]
            nlinarith [sq_pos_of_pos hγ]
    have habs_perp : |inner ℝ η₀_perp h| ≤ (14 / γ ^ 2) * τ := by
      have heq : inner ℝ η₀_perp h = inner ℝ η₀ h - c₀ * inner ℝ x₀ h := by
        dsimp [η₀_perp]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rw [heq]
      have h1' : |inner ℝ η₀ h - c₀ * inner ℝ x₀ h| ≤
          |inner ℝ η₀ h| + c₀ * |inner ℝ x₀ h| := by
        calc |inner ℝ η₀ h - c₀ * inner ℝ x₀ h|
            ≤ |inner ℝ η₀ h| + |c₀ * inner ℝ x₀ h| := abs_sub _ _
          _ = |inner ℝ η₀ h| + c₀ * |inner ℝ x₀ h| := by
                rw [abs_mul, abs_of_nonneg hc₀_pos]
      have h1c : 1 + c₀ ≤ 7 / γ ^ 2 := by
        have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
        have h1le : (1 : ℝ) ≤ 1 / γ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hγ)]; linarith
        have hsum : 1 / γ ^ 2 + 6 / γ ^ 2 = 7 / γ ^ 2 := by ring
        linarith
      calc |inner ℝ η₀ h - c₀ * inner ℝ x₀ h|
          ≤ 2 * τ + c₀ * (2 * τ) := by nlinarith [habs_x₀, habs_η₀]
        _ = 2 * (1 + c₀) * τ := by ring
        _ ≤ 2 * (7 / γ ^ 2) * τ := by nlinarith
        _ = (14 / γ ^ 2) * τ := by ring
    exact ⟨hnorm, habs_x₀, habs_perp⟩
  have he₀_norm : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  have hside0_le : ∀ h ∈ U0, |inner ℝ (‖x₀‖⁻¹ • x₀) h| ≤ (5 / γ) * τ := by
    intro h hh
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (inv_nonneg.2 hx₀_pos.le)]
    have h2τ := (hshift_bounds h hh).2.1
    calc ‖x₀‖⁻¹ * |inner ℝ x₀ h|
        ≤ (7 * γ / 16)⁻¹ * (2 * τ) :=
          mul_le_mul (inv_anti₀ (by positivity) hx₀_ge) h2τ (abs_nonneg _) (by positivity)
      _ ≤ (5 / γ) * τ := by
          have heq : (7 * γ / 16)⁻¹ * (2 * τ) = (32 / 7) / γ * τ := by
            field_simp [hγ.ne']; ring
          rw [heq]
          have : (32 / 7 : ℝ) / γ ≤ 5 / γ := div_le_div_of_nonneg_right (by norm_num) hγ.le
          nlinarith
  constructor
  · let i0 : Fin d := ⟨0, hd⟩
    let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ => ‖x₀‖⁻¹ • x₀
    have hv_orth : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := by rw [Set.mem_singleton_iff] at hi hj; rw [hi, hj]
      have : (⟨i, hi⟩ : ({i0} : Set (Fin d))) = ⟨j, hj⟩ := Subtype.ext hij
      simp [this, v, he₀_norm]
    obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    let side : Fin d → ℝ := fun i => if i = i0 then (5 / γ) * τ else Real.sqrt (2 * τ)
    have hvol := volume_le_of_orthonormalBasis_box b (side := side)
      (fun i => by dsimp [side]; split_ifs <;> positivity) fun h hh i => by
        dsimp [side]
        split_ifs with hi
        · subst hi
          rw [hb i0 (Set.mem_singleton i0)]
          exact hside0_le h hh
        · calc |inner ℝ (b i) h| ≤ ‖b i‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ = ‖h‖ := by rw [b.orthonormal.1 i, one_mul]
            _ ≤ Real.sqrt (2 * τ) := (hshift_bounds h hh).1
    rw [hvol_eq]
    refine hvol.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hprod_rest : ∏ i ∈ Finset.univ.erase i0, (2 * side i) =
        (2 * Real.sqrt (2 * τ)) ^ (d - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i0, (2 * side i) =
          ∏ _ ∈ Finset.univ.erase i0, (2 * Real.sqrt (2 * τ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.1 hi).1
        simp [side, hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_rest]
    simp only [side, ↓reduceIte]
    ring
  · intro hperp_ne
    have hperp_orth : inner ℝ x₀ η₀_perp = 0 := by
      dsimp [η₀_perp, c₀]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
      field_simp [hx₀_pos.ne']
      ring
    have hperp_pos : 0 < ‖η₀_perp‖ := norm_pos_iff.2 hperp_ne
    have he₁_norm : ‖‖η₀_perp‖⁻¹ • η₀_perp‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hperp_pos.le),
        inv_mul_cancel₀ hperp_pos.ne']
    have hd2 : 2 ≤ d := by
      by_contra hdlt
      have hd1 : d = 1 := by omega
      subst hd1
      have h0_eq : ∃ c : ℝ, η₀_perp = c • x₀ := by
        have hx0_ne : x₀.ofLp 0 ≠ 0 := by
          intro h0
          apply hx₀_pos.ne'
          rw [EuclideanSpace.norm_eq]
          simp [Finset.univ_unique, Fin.default_eq_zero, h0]
        refine ⟨η₀_perp.ofLp 0 / x₀.ofLp 0, ?_⟩
        ext i; fin_cases i
        simp [div_mul_cancel₀ _ hx0_ne]
      rcases h0_eq with ⟨c, hc⟩
      rw [hc, inner_smul_right, real_inner_self_eq_norm_sq] at hperp_orth
      have hc0 : c = 0 := (mul_eq_zero.1 hperp_orth).resolve_right (sq_pos_of_pos hx₀_pos).ne'
      exact hperp_ne (by simp [hc, hc0])
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun i => if i = i0 then ‖x₀‖⁻¹ • x₀ else ‖η₀_perp‖⁻¹ • η₀_perp
    have hv_orth : Orthonormal ℝ (({i0, i1} : Set (Fin d)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [v, he₀_norm]
      · simp only [Subtype.mk.injEq, hi01, ↓reduceIte, Set.domRestrict_apply, v, hi01.symm]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hperp_orth]
        simp
      · simp only [Subtype.mk.injEq, hi01.symm, ↓reduceIte, Set.domRestrict_apply, v]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm, hperp_orth]
        simp
      · simp [v, hi01.symm, he₁_norm]
    obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    let side : Fin d → ℝ := fun i =>
      if i = i0 then (5 / γ) * τ
      else if i = i1 then (14 / γ ^ 2) * τ / ‖η₀_perp‖
      else Real.sqrt (2 * τ)
    have hvol := volume_le_of_orthonormalBasis_box b (side := side)
      (fun i => by dsimp [side]; split_ifs <;> positivity) fun h hh i => by
        dsimp [side]
        split_ifs with h0i h1i
        · subst h0i
          rw [hb i0 (Set.mem_insert i0 _)]
          simpa [v] using hside0_le h hh
        · subst h1i
          rw [hb i1 (Set.mem_insert_of_mem i0 (Set.mem_singleton i1))]
          simp only [v, hi01.symm, ↓reduceIte]
          rw [inner_smul_left, RCLike.conj_to_real, abs_mul,
            abs_of_nonneg (inv_nonneg.2 hperp_pos.le), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hshift_bounds h hh).2.2 hperp_pos.le
        · calc |inner ℝ (b i) h| ≤ ‖b i‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ = ‖h‖ := by rw [b.orthonormal.1 i, one_mul]
            _ ≤ Real.sqrt (2 * τ) := (hshift_bounds h hh).1
    rw [hvol_eq]
    refine hvol.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase _ _ hi1_mem]
    have hprod_rest : ∏ i ∈ (Finset.univ.erase i0).erase i1, (2 * side i) =
        (2 * Real.sqrt (2 * τ)) ^ (d - 2) := by
      have hcongr : ∏ i ∈ (Finset.univ.erase i0).erase i1, (2 * side i) =
          ∏ _ ∈ (Finset.univ.erase i0).erase i1, (2 * Real.sqrt (2 * τ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have h1 : i ≠ i1 := (Finset.mem_erase.1 hi).1
        have h0 : i ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        simp [side, h0, h1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        Nat.sub_sub]
    rw [hprod_rest]
    simp only [side, ↓reduceIte, hi01.symm]
    ring

/-- Algebraic cancellation along a common ray:
`(s₁ w - x₁) - (s₁ / s₂) (s₂ w - x₂) = -(x₁ - (s₁ / s₂) x₂)`. -/
private theorem ray_eta_sub_eq_neg {d : ℕ} {s₁ s₂ : ℝ} (hs₂ : s₂ ≠ 0)
    (w x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    (s₁ • w - x₁) - (s₁ / s₂) • (s₂ • w - x₂) = -(x₁ - (s₁ / s₂) • x₂) := by
  have hsmul : (s₁ / s₂) • (s₂ • w) = s₁ • w := by
    rw [smul_smul, div_mul_cancel₀ _ hs₂]
  calc (s₁ • w - x₁) - (s₁ / s₂) • (s₂ • w - x₂)
      = (s₁ • w - (s₁ / s₂) • (s₂ • w)) - (x₁ - (s₁ / s₂) • x₂) := by module
    _ = -(x₁ - (s₁ / s₂) • x₂) := by rw [hsmul, sub_self, zero_sub]

/-- Common norm bound `‖x₁ - (s₁/s₂) x₂‖ ≤ √(2τ)` for two points on the same ray in `S_τ`. -/
private theorem ray_diff_norm_le {d : ℕ} {τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d)}
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs12 : s₁ ≤ s₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : (x₁, s₁ • w - x₁) ∈ nearPolaritySet K τ)
    (hx₂ : (x₂, s₂ • w - x₂) ∈ nearPolaritySet K τ) :
    ‖x₁ - (s₁ / s₂) • x₂‖ ≤ Real.sqrt (2 * τ) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs12
  set lam : ℝ := s₁ / s₂
  set η₁ := s₁ • w - x₁
  set η₂ := s₂ • w - x₂
  set v := x₁ - lam • x₂
  have hlam_pos : 0 < lam := div_pos hs₁ hs₂
  have hlam_le1 : lam ≤ 1 := (div_le_one hs₂).2 hs12
  have hη_v : η₁ - lam • η₂ = -v := ray_eta_sub_eq_neg hs₂.ne' w x₁ x₂
  have h11 : 1 - τ ≤ inner ℝ η₁ x₁ := hx₁.2.2
  have h22 : 1 - τ ≤ inner ℝ η₂ x₂ := hx₂.2.2
  have h12_le : inner ℝ η₁ x₂ ≤ 1 := (mem_polarBody_iff.1 hx₁.2.1) x₂ hx₂.1
  have h21_le : inner ℝ η₂ x₁ ≤ 1 := (mem_polarBody_iff.1 hx₂.2.1) x₁ hx₁.1
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * τ := by
    have heq : -(‖v‖ ^ 2) = inner ℝ (η₁ - lam • η₂) (x₁ - lam • x₂) := by
      rw [hη_v, inner_neg_left, real_inner_self_eq_norm_sq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right] at heq
    simp only [RCLike.conj_to_real] at heq
    have hp1 : 0 ≤ lam * (1 - inner ℝ η₁ x₂) := mul_nonneg hlam_pos.le (sub_nonneg.2 h12_le)
    have hp2 : 0 ≤ lam * (1 - inner ℝ η₂ x₁) := mul_nonneg hlam_pos.le (sub_nonneg.2 h21_le)
    have hp3 : 0 ≤ lam * lam * (inner ℝ η₂ x₂ - (1 - τ)) :=
      mul_nonneg (mul_nonneg hlam_pos.le hlam_pos.le) (sub_nonneg.2 h22)
    have hlam2 : lam * lam ≤ 1 := by nlinarith
    have hsq : 0 ≤ (1 - lam) ^ 2 := sq_nonneg _
    have h2τ_nn : 0 ≤ τ := by
      have hle : inner ℝ η₁ x₁ ≤ 1 := (mem_polarBody_iff.1 hx₁.2.1) x₁ hx₁.1
      linarith
    have hprod_tau : lam * lam * τ ≤ τ := by nlinarith
    linarith
  have h2τ_nn : 0 ≤ 2 * τ := le_trans (sq_nonneg ‖v‖) hv_sq
  rw [Real.le_sqrt (norm_nonneg v) h2τ_nn]
  exact hv_sq

/-- Lower-point ray-separation bound: `(s₂ - s₁) / s₂ ≤ τ + ‖η₁⊥‖ √(2τ)`. -/
private theorem ray_separation_lower {d : ℕ} {γ τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) {w : EuclideanSpace ℝ (Fin d)}
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs12 : s₁ ≤ s₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : (x₁, s₁ • w - x₁) ∈ nearPolaritySet K τ)
    (hx₂ : (x₂, s₂ • w - x₂) ∈ nearPolaritySet K τ) :
    let η₁ := s₁ • w - x₁
    let η₁_perp := η₁ - (inner ℝ η₁ x₁ / ‖x₁‖ ^ 2) • x₁
    (s₂ - s₁) / s₂ ≤ τ + ‖η₁_perp‖ * Real.sqrt (2 * τ) := by
  intro η₁ η₁_perp
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs12
  set lam : ℝ := s₁ / s₂
  set δ : ℝ := (s₂ - s₁) / s₂
  set η₂ := s₂ • w - x₂
  set v := x₁ - lam • x₂
  have hlam_pos : 0 < lam := div_pos hs₁ hs₂
  have hδ_eq : δ = 1 - lam := by dsimp [δ, lam]; field_simp [hs₂.ne']
  have hv_norm : ‖v‖ ≤ Real.sqrt (2 * τ) := ray_diff_norm_le hs₁ hs12 hx₁ hx₂
  have hη_v : η₁ - lam • η₂ = -v := ray_eta_sub_eq_neg hs₂.ne' w x₁ x₂
  obtain ⟨_, _, hin1, _, hx₁_ge, _, _⟩ := nearPolarity_point_bounds hK hτ hx₁
  have hx₁_pos : 0 < ‖x₁‖ := lt_of_lt_of_le (by have := hK.γ_pos; positivity) hx₁_ge
  set c₁ : ℝ := inner ℝ η₁ x₁ / ‖x₁‖ ^ 2
  have hc₁_pos : 0 < c₁ := div_pos (by linarith) (sq_pos_of_pos hx₁_pos)
  have h11 : 1 - τ ≤ inner ℝ η₁ x₁ := hx₁.2.2
  have h12_le : inner ℝ η₁ x₂ ≤ 1 := (mem_polarBody_iff.1 hx₁.2.1) x₂ hx₂.1
  have h21_le : inner ℝ η₂ x₁ ≤ 1 := (mem_polarBody_iff.1 hx₂.2.1) x₁ hx₁.1
  have hη₁v : δ - τ ≤ inner ℝ η₁ v := by
    have hlam_x₂ : lam • x₂ = x₁ - v := by dsimp [v]; abel
    have hcalc : lam * inner ℝ η₁ x₂ = inner ℝ η₁ x₁ - inner ℝ η₁ v := by
      rw [← inner_smul_right, hlam_x₂, inner_sub_right]
    nlinarith
  have hx₁v : inner ℝ x₁ v ≤ -δ + τ := by
    have hlam_η₂ : lam • η₂ = η₁ + v := by
      calc lam • η₂ = η₁ - (η₁ - lam • η₂) := by abel
        _ = η₁ - (-v) := by rw [hη_v]
        _ = η₁ + v := sub_neg_eq_add _ _
    have hcalc : lam * inner ℝ η₂ x₁ = inner ℝ η₁ x₁ + inner ℝ x₁ v := by
      calc lam * inner ℝ η₂ x₁ = inner ℝ (lam • η₂) x₁ := by
              rw [inner_smul_left]; simp
        _ = inner ℝ (η₁ + v) x₁ := by rw [hlam_η₂]
        _ = inner ℝ η₁ x₁ + inner ℝ x₁ v := by rw [inner_add_left, real_inner_comm v x₁]
    nlinarith
  have hdecomp : inner ℝ η₁ v = c₁ * inner ℝ x₁ v + inner ℝ η₁_perp v := by
    have hsub : inner ℝ η₁_perp v = inner ℝ η₁ v - c₁ * inner ℝ x₁ v := by
      change inner ℝ (η₁ - c₁ • x₁) v = inner ℝ η₁ v - c₁ * inner ℝ x₁ v
      rw [inner_sub_left, inner_smul_left]; simp
    linarith
  have hperp_le : inner ℝ η₁_perp v ≤ ‖η₁_perp‖ * Real.sqrt (2 * τ) :=
    (real_inner_le_norm η₁_perp v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  have hcomb : (1 + c₁) * δ ≤ (1 + c₁) * τ + ‖η₁_perp‖ * Real.sqrt (2 * τ) := by nlinarith
  have hdiv : δ ≤ ((1 + c₁) * τ + ‖η₁_perp‖ * Real.sqrt (2 * τ)) / (1 + c₁) :=
    (le_div_iff₀ (by linarith : 0 < 1 + c₁)).2 (by linarith)
  have hstep : ((1 + c₁) * τ + ‖η₁_perp‖ * Real.sqrt (2 * τ)) / (1 + c₁) ≤
      τ + ‖η₁_perp‖ * Real.sqrt (2 * τ) := by
    rw [add_div, mul_div_cancel_left₀ _ (by linarith)]
    have : ‖η₁_perp‖ * Real.sqrt (2 * τ) / (1 + c₁) ≤ ‖η₁_perp‖ * Real.sqrt (2 * τ) :=
      div_le_self (by positivity) (by linarith)
    linarith
  exact hdiv.trans hstep

/-- Upper-point ray-separation bound: `(s₂ - s₁) / s₂ ≤ 2τ + ‖η₂⊥‖ √(2τ)`. -/
private theorem ray_separation_upper {d : ℕ} {γ τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) {w : EuclideanSpace ℝ (Fin d)}
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs12 : s₁ ≤ s₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : (x₁, s₁ • w - x₁) ∈ nearPolaritySet K τ)
    (hx₂ : (x₂, s₂ • w - x₂) ∈ nearPolaritySet K τ) :
    let η₂ := s₂ • w - x₂
    let η₂_perp := η₂ - (inner ℝ η₂ x₂ / ‖x₂‖ ^ 2) • x₂
    (s₂ - s₁) / s₂ ≤ 2 * τ + ‖η₂_perp‖ * Real.sqrt (2 * τ) := by
  intro η₂ η₂_perp
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs12
  set lam : ℝ := s₁ / s₂
  set δ : ℝ := (s₂ - s₁) / s₂
  set η₁ := s₁ • w - x₁
  set v := x₁ - lam • x₂
  have hlam_pos : 0 < lam := div_pos hs₁ hs₂
  have hlam_le1 : lam ≤ 1 := (div_le_one hs₂).2 hs12
  have hδ_eq : δ = 1 - lam := by dsimp [δ, lam]; field_simp [hs₂.ne']
  have hδ_nn : 0 ≤ δ := by linarith
  have hv_norm : ‖v‖ ≤ Real.sqrt (2 * τ) := ray_diff_norm_le hs₁ hs12 hx₁ hx₂
  have hη_v : η₁ - lam • η₂ = -v := ray_eta_sub_eq_neg hs₂.ne' w x₁ x₂
  obtain ⟨hx₂_le, _, hin2, _, hx₂_ge, _, _⟩ := nearPolarity_point_bounds hK hτ hx₂
  have hx₂_pos : 0 < ‖x₂‖ := lt_of_lt_of_le (by have := hK.γ_pos; positivity) hx₂_ge
  set c₂ : ℝ := inner ℝ η₂ x₂ / ‖x₂‖ ^ 2
  have hc₂_ge : 7 / 2 ≤ c₂ := by
    dsimp [c₂]
    rw [le_div_iff₀ (sq_pos_of_pos hx₂_pos)]
    nlinarith [norm_nonneg x₂]
  have hc₂_pos : 0 < c₂ := by linarith
  have h11 : 1 - τ ≤ inner ℝ η₁ x₁ := hx₁.2.2
  have h22 : 1 - τ ≤ inner ℝ η₂ x₂ := hx₂.2.2
  have h22_le : inner ℝ η₂ x₂ ≤ 1 := (mem_polarBody_iff.1 hx₂.2.1) x₂ hx₂.1
  have h21_le : inner ℝ η₂ x₁ ≤ 1 := (mem_polarBody_iff.1 hx₂.2.1) x₁ hx₁.1
  have hη₂v : inner ℝ η₂ v ≤ δ + lam * τ := by
    have hx₁_eq : x₁ = lam • x₂ + v := by dsimp [v]; abel
    have hcalc : inner ℝ η₂ x₁ = lam * inner ℝ η₂ x₂ + inner ℝ η₂ v := by
      rw [hx₁_eq, inner_add_right, inner_smul_right]
    nlinarith
  have hexp : 1 - τ ≤ lam ^ 2 + lam * (inner ℝ η₂ v - inner ℝ x₂ v) := by
    have hη₁_eq : η₁ = lam • η₂ - v := by
      calc η₁ = lam • η₂ + (η₁ - lam • η₂) := by abel
        _ = lam • η₂ + (-v) := by rw [hη_v]
        _ = lam • η₂ - v := by abel
    have hx₁_eq : x₁ = lam • x₂ + v := by dsimp [v]; abel
    have hcalc : inner ℝ η₁ x₁ =
        lam ^ 2 * inner ℝ η₂ x₂ + lam * (inner ℝ η₂ v - inner ℝ x₂ v) - ‖v‖ ^ 2 := by
      rw [hη₁_eq, hx₁_eq, inner_sub_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm v x₂, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      ring
    nlinarith [sq_nonneg ‖v‖, sq_nonneg lam]
  have hident : inner ℝ η₂ v - inner ℝ x₂ v =
      (1 - c₂⁻¹) * inner ℝ η₂ v + c₂⁻¹ * inner ℝ η₂_perp v := by
    have hperp : inner ℝ η₂_perp v = inner ℝ η₂ v - c₂ * inner ℝ x₂ v := by
      change inner ℝ (η₂ - c₂ • x₂) v = inner ℝ η₂ v - c₂ * inner ℝ x₂ v
      rw [inner_sub_left, inner_smul_left]; simp
    field_simp [hc₂_pos.ne']
    linarith
  have hc₂_inv_pos : 0 < c₂⁻¹ := inv_pos.2 hc₂_pos
  have hc₂_inv_le : c₂⁻¹ ≤ 1 := (inv_le_one₀ hc₂_pos).2 (by linarith)
  have h1mc_nn : 0 ≤ 1 - c₂⁻¹ := sub_nonneg.2 hc₂_inv_le
  have h1mc_le1 : 1 - c₂⁻¹ ≤ 1 := by linarith
  have hperp_le : inner ℝ η₂_perp v ≤ ‖η₂_perp‖ * Real.sqrt (2 * τ) :=
    (real_inner_le_norm η₂_perp v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  have hterm1 : (1 - c₂⁻¹) * inner ℝ η₂ v ≤ (1 - c₂⁻¹) * (δ + lam * τ) :=
    mul_le_mul_of_nonneg_left hη₂v h1mc_nn
  have hterm2 : c₂⁻¹ * inner ℝ η₂_perp v ≤ ‖η₂_perp‖ * Real.sqrt (2 * τ) := by
    calc c₂⁻¹ * inner ℝ η₂_perp v
        ≤ c₂⁻¹ * (‖η₂_perp‖ * Real.sqrt (2 * τ)) :=
          mul_le_mul_of_nonneg_left hperp_le hc₂_inv_pos.le
      _ ≤ 1 * (‖η₂_perp‖ * Real.sqrt (2 * τ)) :=
          mul_le_mul_of_nonneg_right hc₂_inv_le (by positivity)
      _ = ‖η₂_perp‖ * Real.sqrt (2 * τ) := one_mul _
  have hlam_t1 : lam * ((1 - c₂⁻¹) * (δ + lam * τ)) ≤ lam * δ + τ := by
    have h1 : (1 - c₂⁻¹) * (δ + lam * τ) ≤ δ + τ := by
      calc (1 - c₂⁻¹) * (δ + lam * τ)
          ≤ 1 * (δ + lam * τ) := mul_le_mul_of_nonneg_right h1mc_le1 (by positivity)
        _ = δ + lam * τ := one_mul _
        _ ≤ δ + 1 * τ := by gcongr
        _ = δ + τ := by rw [one_mul]
    calc lam * ((1 - c₂⁻¹) * (δ + lam * τ))
        ≤ lam * (δ + τ) := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      _ = lam * δ + lam * τ := mul_add lam δ τ
      _ ≤ lam * δ + 1 * τ := by gcongr
      _ = lam * δ + τ := by rw [one_mul]
  have hlam_t2 : lam * (‖η₂_perp‖ * Real.sqrt (2 * τ)) ≤ ‖η₂_perp‖ * Real.sqrt (2 * τ) := by
    calc lam * (‖η₂_perp‖ * Real.sqrt (2 * τ))
        ≤ 1 * (‖η₂_perp‖ * Real.sqrt (2 * τ)) :=
          mul_le_mul_of_nonneg_right hlam_le1 (by positivity)
      _ = ‖η₂_perp‖ * Real.sqrt (2 * τ) := one_mul _
  have hrhs_le : lam * (inner ℝ η₂ v - inner ℝ x₂ v) ≤
      lam * δ + τ + ‖η₂_perp‖ * Real.sqrt (2 * τ) := by
    rw [hident, mul_add]
    have hm1 := mul_le_mul_of_nonneg_left hterm1 hlam_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hterm2 hlam_pos.le
    linarith
  have h1mlam2 : 1 - lam ^ 2 = δ + lam * δ := by rw [hδ_eq]; ring
  linarith

/-- Explicit constant for the near-polarity volume bound `M_K(1 - τ) ≤ C(d, γ) τ^{(d+3)/2}`. -/
noncomputable def nearPolarityConst (d : ℕ) (γ : ℝ) : ℝ :=
  (d : ℝ) * (1 / 2 + 2 / γ) ^ d * (1680 / γ ^ 3) * (2 * Real.sqrt 2) ^ (d - 1)

theorem nearPolarityConst_pos {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    0 < nearPolarityConst d γ := by
  unfold nearPolarityConst
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  positivity

/-- **Optimal Near-Polarity Measure Bound**: for any `γ`-canonical convex body `K ⊆ ℝᵈ`
(`d ≥ 1`) and `0 < τ ≤ 1/8`,
`vol_{2d}({ (x, η) ∈ K × K° | ⟪η, x⟫ ≥ 1 - τ }) ≤ nearPolarityConst d γ * τ^{(d+3)/2} * ω_d`. -/
theorem volume_nearPolaritySet_le {d : ℕ} (hd : 1 ≤ d) {γ τ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) :
    (volume.prod volume) (nearPolaritySet K τ) ≤
      ENNReal.ofReal (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), 0, fun h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp ⟨0, hd⟩) h
      simp at this⟩⟩
  have hγ := hK.γ_pos
  have hγ1 := hK.γ_le_one
  set R : ℝ := 1 / 2 + 2 / γ
  have hR_ge : 5 / 2 ≤ R := by
    have : (2 : ℝ) ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith
    dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  set S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := nearPolaritySet K τ
  have hS_meas : MeasurableSet S := (isClosed_nearPolaritySet K τ).measurableSet
  let T : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { p | (p.2, p.1 - p.2) ∈ S }
  have hT_meas : MeasurableSet T :=
    hS_meas.preimage (measurable_snd.prodMk (measurable_fst.sub measurable_snd))
  let indS : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    S.indicator (fun _ => 1)
  let indT : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    T.indicator (fun _ => 1)
  have hindS_meas : Measurable indS := measurable_const.indicator hS_meas
  have hindT_meas : Measurable indT := measurable_const.indicator hT_meas
  have hprod_eq : (volume.prod volume) S =
      ∫⁻ u : EuclideanSpace ℝ (Fin d), volume { x | (x, u - x) ∈ S } := by
    rw [← lintegral_indicator_one hS_meas]
    change (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), indS z
        ∂volume.prod volume) = _
    rw [MeasureTheory.lintegral_prod indS hindS_meas.aemeasurable]
    have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
        (∫⁻ η : EuclideanSpace ℝ (Fin d), indS (x, η)) =
          ∫⁻ u : EuclideanSpace ℝ (Fin d), indT (u, x) := fun x => by
      have hmeas_sub : Measurable (fun u : EuclideanSpace ℝ (Fin d) => u - x) :=
        measurable_id.sub measurable_const
      have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) => u - x) volume volume := by
        refine ⟨hmeas_sub, ?_⟩
        ext s hs
        rw [Measure.map_apply hmeas_sub hs]
        have hpre : (fun u : EuclideanSpace ℝ (Fin d) => u - x) ⁻¹' s =
            (fun u => (-x) + u) ⁻¹' s := by
          ext u; simp [sub_eq_add_neg, add_comm]
        rw [hpre, MeasureTheory.measure_preimage_add]
      have heq : ∀ u, indT (u, x) = indS (x, u - x) := fun u => by
        by_cases h : (x, u - x) ∈ S <;> simp [indS, indT, T, h]
      simp_rw [heq]
      have hmeas_f : Measurable (fun η : EuclideanSpace ℝ (Fin d) => indS (x, η)) :=
        hindS_meas.comp (measurable_const.prodMk measurable_id)
      exact (hmp.lintegral_comp hmeas_f).symm
    simp_rw [hshift]
    rw [lintegral_lintegral_swap (f := fun x u => indT (u, x))
      (hindT_meas.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
    refine lintegral_congr fun u => ?_
    have hslice_meas : MeasurableSet { x : EuclideanSpace ℝ (Fin d) | (x, u - x) ∈ S } :=
      hS_meas.preimage (measurable_id.prodMk (measurable_const.sub measurable_id))
    have heq : ∀ x, indT (u, x) =
        ({ x : EuclideanSpace ℝ (Fin d) | (x, u - x) ∈ S }).indicator 1 x := fun x => by
      by_cases h : (x, u - x) ∈ S <;> simp [indT, T, h]
    simp_rw [heq]
    rw [lintegral_indicator_one hslice_meas]
  have hf_meas :
      Measurable (fun u : EuclideanSpace ℝ (Fin d) => volume { x | (x, u - x) ∈ S }) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) => volume { x | (x, u - x) ∈ S }) =
        fun u => ∫⁻ x : EuclideanSpace ℝ (Fin d), indT (u, x) := by
      ext u
      have hslice_meas : MeasurableSet { x : EuclideanSpace ℝ (Fin d) | (x, u - x) ∈ S } :=
        hS_meas.preimage (measurable_id.prodMk (measurable_const.sub measurable_id))
      have h : ∀ x, indT (u, x) =
          ({ x : EuclideanSpace ℝ (Fin d) | (x, u - x) ∈ S }).indicator 1 x := fun x => by
        by_cases hx : (x, u - x) ∈ S <;> simp [indT, T, hx]
      simp_rw [h]
      rw [lintegral_indicator_one hslice_meas]
    rw [heq]
    exact hindT_meas.lintegral_prod_right'
  rw [hprod_eq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_meas,
    finrank_euclideanSpace_fin]
  set C_ray : ℝ := R ^ d * (1680 / γ ^ 3) * (2 * Real.sqrt 2) ^ (d - 1)
  have hpow_tau : τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1) * τ =
      (2 * Real.sqrt 2) ^ (d - 1) * τ ^ (((d : ℝ) + 3) / 2) := by
    have hrt : Real.sqrt (2 * τ) = Real.sqrt 2 * τ ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow τ]
    rw [hrt, ← mul_assoc, mul_pow, ← Real.rpow_natCast (τ ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul hτ0.le]
    have hexp : τ * ((2 * Real.sqrt 2) ^ (d - 1) * τ ^ ((1 : ℝ) / 2 * (d - 1 : ℕ))) * τ =
        (2 * Real.sqrt 2) ^ (d - 1) * (τ ^ (1 : ℝ) * τ ^ (1 : ℝ) *
          τ ^ ((1 : ℝ) / 2 * ((d - 1 : ℕ) : ℝ))) := by
      rw [Real.rpow_one]; ring
    rw [hexp, ← Real.rpow_add hτ0, ← Real.rpow_add hτ0]
    congr 2
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hcast]; ring
  have hradial : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) *
          volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S }) ≤
      ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) := by
    intro w
    have hw_norm : ‖(w : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    set I : Set ℝ :=
      { r : ℝ | 0 < r ∧ ({ x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S }).Nonempty }
    have hI_sub : I ⊆ Set.Icc 1 R := by
      rintro r ⟨hr0, x, hx⟩
      have hpb := nearPolarity_point_bounds hK hτ hx
      have hnorm_rw : ‖x + (r • (w : EuclideanSpace ℝ (Fin d)) - x)‖ = r := by
        rw [add_sub_cancel, norm_smul, Real.norm_of_nonneg hr0.le, hw_norm, mul_one]
      rw [hnorm_rw] at hpb
      exact ⟨hpb.2.2.2.2.2.1, hpb.2.2.2.2.2.2⟩
    by_cases hIne : I.Nonempty
    · set a : ℝ := sInf I
      set b : ℝ := sSup I
      have hI_bdd_above : BddAbove I := ⟨R, fun r hr => (hI_sub hr).2⟩
      have hI_bdd_below : BddBelow I := ⟨1, fun r hr => (hI_sub hr).1⟩
      have ha_ge : 1 ≤ a := le_csInf hIne fun r hr => (hI_sub hr).1
      have hb_le : b ≤ R := csSup_le hIne fun r hr => (hI_sub hr).2
      have hab : a ≤ b := by
        obtain ⟨r₀, hr₀⟩ := hIne
        exact (csInf_le hI_bdd_below hr₀).trans (le_csSup hI_bdd_above hr₀)
      set L : ℝ := b - a
      have hL_nn : 0 ≤ L := sub_nonneg.2 hab
      have hI_icc : I ⊆ Set.Icc a b := fun r hr =>
        ⟨csInf_le hI_bdd_below hr, le_csSup hI_bdd_above hr⟩
      have hrestrict : (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S }) ≤
          ∫⁻ r in Set.Icc a b,
            ENNReal.ofReal (r ^ (d - 1)) *
              volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ I
        · rw [Set.indicator_of_mem hr.1, Set.indicator_of_mem (hI_icc hr)]
        · by_cases hr0 : 0 < r
          · have hem : { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } = ∅ :=
              Set.not_nonempty_iff_eq_empty.1 fun hne => hr ⟨hr0, hne⟩
            rw [Set.indicator_of_mem hr0, hem, measure_empty, mul_zero]
            exact zero_le
          · rw [Set.indicator_of_notMem hr0]; exact zero_le
      by_cases hL_small : L ≤ 12 * R * τ
      · have hpt : ∀ r ∈ Set.Icc a b,
            ENNReal.ofReal (r ^ (d - 1)) *
              volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } ≤
            ENNReal.ofReal (R ^ (d - 1) * ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1))) := by
          intro r hr
          by_cases hrI : r ∈ I
          · obtain ⟨_, x₀, hx₀⟩ := hrI
            have hfib := (fiber_volume_bounds hd hK hτ0 hτ hx₀).1
            have hr_le : r ^ (d - 1) ≤ R ^ (d - 1) :=
              pow_le_pow_left₀ (by linarith [hr.1]) (hr.2.trans hb_le) _
            calc ENNReal.ofReal (r ^ (d - 1)) *
                  volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S }
                ≤ ENNReal.ofReal (R ^ (d - 1)) *
                    ENNReal.ofReal ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1)) :=
                  mul_le_mul' (ENNReal.ofReal_le_ofReal hr_le) hfib
              _ = ENNReal.ofReal (R ^ (d - 1) *
                    ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1))) :=
                  (ENNReal.ofReal_mul (by positivity)).symm
          · have hr0 : 0 < r := by linarith [hr.1]
            have hem : { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } = ∅ :=
              Set.not_nonempty_iff_eq_empty.1 fun hne => hrI ⟨hr0, hne⟩
            rw [hem, measure_empty, mul_zero]; exact zero_le
        calc (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S })
            ≤ ∫⁻ r in Set.Icc a b,
                ENNReal.ofReal (R ^ (d - 1) *
                  ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1))) :=
              hrestrict.trans (setLIntegral_mono' measurableSet_Icc hpt)
          _ = ENNReal.ofReal (R ^ (d - 1) *
                ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1))) * ENNReal.ofReal L := by
              rw [setLIntegral_const, Real.volume_Icc]
          _ = ENNReal.ofReal (R ^ (d - 1) *
                ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1)) * L) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) := by
              apply ENNReal.ofReal_le_ofReal
              calc R ^ (d - 1) * ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1)) * L
                  ≤ R ^ (d - 1) * ((10 / γ) * τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1)) *
                      (12 * R * τ) := by gcongr
                _ = R ^ (d - 1 + 1) * (120 / γ) *
                      (τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1) * τ) := by
                      rw [pow_succ]; ring
                _ = R ^ d * (120 / γ) *
                      ((2 * Real.sqrt 2) ^ (d - 1) * τ ^ (((d : ℝ) + 3) / 2)) := by
                      rw [Nat.sub_add_cancel hd, hpow_tau]
                _ ≤ C_ray * τ ^ (((d : ℝ) + 3) / 2) := by
                      dsimp [C_ray]
                      have hγ_le : 120 / γ ≤ 1680 / γ ^ 3 := by
                        rw [div_le_div_iff₀ hγ (pow_pos hγ 3)]
                        have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
                        nlinarith [sq_pos_of_pos hγ]
                      have hpow_nn : 0 ≤ R ^ d * (2 * Real.sqrt 2) ^ (d - 1) *
                          τ ^ (((d : ℝ) + 3) / 2) := by positivity
                      nlinarith
      · push Not at hL_small
        have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_small.le
        have hpt : ∀ r ∈ Set.Icc a b,
            ENNReal.ofReal (r ^ (d - 1)) *
              volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } ≤
            ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2) / L) := by
          intro r hr
          by_cases hrI : r ∈ I
          · obtain ⟨hr0, x₀, hx₀⟩ := hrI
            set η₀ := r • (w : EuclideanSpace ℝ (Fin d)) - x₀
            set η₀_perp := η₀ - (inner ℝ η₀ x₀ / ‖x₀‖ ^ 2) • x₀
            have hperp_lb : L / (6 * R * Real.sqrt (2 * τ)) ≤ ‖η₀_perp‖ := by
              have hr_le_R : r ≤ R := (hI_sub ⟨hr0, x₀, hx₀⟩).2
              by_cases hside : L / 2 ≤ r - a
              · have hex : ∃ r₁ ∈ I, r₁ < a + L / 6 :=
                  exists_lt_of_csInf_lt hIne (by linarith)
                obtain ⟨r₁, ⟨hr₁0, x₁, hx₁⟩, hr₁_lt⟩ := hex
                have hr₁_le : r₁ ≤ r := by linarith
                have hsep := ray_separation_upper hK hτ0 hτ hr₁0 hr₁_le hx₁ hx₀
                have hδ_lb : L / (3 * R) ≤ (r - r₁) / r := by
                  have hnum : L / 3 ≤ r - r₁ := by linarith
                  calc L / (3 * R) = (L / 3) / R := by field_simp [hR_pos.ne']
                    _ ≤ (r - r₁) / R := div_le_div_of_nonneg_right hnum hR_pos.le
                    _ ≤ (r - r₁) / r := div_le_div_of_nonneg_left (by linarith) hr0 hr_le_R
                have h2τ_lt : 2 * τ ≤ L / (6 * R) := by
                  rw [le_div_iff₀ (by positivity)]; linarith
                have hmul_lb : L / (6 * R) ≤ ‖η₀_perp‖ * Real.sqrt (2 * τ) := by
                  have : L / (3 * R) = 2 * (L / (6 * R)) := by field_simp [hR_pos.ne']; ring
                  linarith
                rw [div_le_iff₀ (by positivity)]
                calc L = (L / (6 * R)) * (6 * R) := by field_simp [hR_pos.ne']
                  _ ≤ (‖η₀_perp‖ * Real.sqrt (2 * τ)) * (6 * R) := by gcongr
                  _ = ‖η₀_perp‖ * (6 * R * Real.sqrt (2 * τ)) := by ring
              · push Not at hside
                have hex : ∃ r₂ ∈ I, b - L / 6 < r₂ :=
                  exists_lt_of_lt_csSup hIne (by linarith)
                obtain ⟨r₂, ⟨hr₂0, x₂, hx₂⟩, hr₂_gt⟩ := hex
                have hr₂_le_R : r₂ ≤ R := (hI_sub ⟨hr₂0, x₂, hx₂⟩).2
                have hrr₂ : r ≤ r₂ := by linarith
                have hsep := ray_separation_lower hK hτ0 hτ hr0 hrr₂ hx₀ hx₂
                have hδ_lb : L / (3 * R) ≤ (r₂ - r) / r₂ := by
                  have hnum : L / 3 ≤ r₂ - r := by linarith
                  calc L / (3 * R) = (L / 3) / R := by field_simp [hR_pos.ne']
                    _ ≤ (r₂ - r) / R := div_le_div_of_nonneg_right hnum hR_pos.le
                    _ ≤ (r₂ - r) / r₂ := div_le_div_of_nonneg_left (by linarith) hr₂0 hr₂_le_R
                have hτ_lt : τ ≤ L / (6 * R) := by
                  rw [le_div_iff₀ (by positivity)]; linarith
                have hmul_lb : L / (6 * R) ≤ ‖η₀_perp‖ * Real.sqrt (2 * τ) := by
                  have : L / (3 * R) = 2 * (L / (6 * R)) := by field_simp [hR_pos.ne']; ring
                  linarith
                rw [div_le_iff₀ (by positivity)]
                calc L = (L / (6 * R)) * (6 * R) := by field_simp [hR_pos.ne']
                  _ ≤ (‖η₀_perp‖ * Real.sqrt (2 * τ)) * (6 * R) := by gcongr
                  _ = ‖η₀_perp‖ * (6 * R * Real.sqrt (2 * τ)) := by ring
            have hperp_pos : 0 < ‖η₀_perp‖ := lt_of_lt_of_le (by positivity) hperp_lb
            have hperp_ne : η₀_perp ≠ 0 := norm_pos_iff.1 hperp_pos
            have hd2 : 2 ≤ d := by
              by_contra hdlt
              have hd1 : d = 1 := by omega
              subst hd1
              have hx₀_pos : 0 < ‖x₀‖ :=
                lt_of_lt_of_le (by positivity) (nearPolarity_point_bounds hK hτ hx₀).2.2.2.2.1
              have hperp_orth : inner ℝ x₀ η₀_perp = 0 := by
                dsimp [η₀_perp]
                rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
                field_simp [hx₀_pos.ne']; ring
              have hx0_ne : x₀.ofLp 0 ≠ 0 := by
                intro h0; apply hx₀_pos.ne'
                have hx0_zero : x₀ = 0 := by ext i; fin_cases i; exact h0
                simp [hx0_zero]
              have hc : η₀_perp = (η₀_perp.ofLp 0 / x₀.ofLp 0) • x₀ := by
                ext i; fin_cases i; simp [div_mul_cancel₀ _ hx0_ne]
              rw [hc, inner_smul_right, real_inner_self_eq_norm_sq] at hperp_orth
              have hc0 := (mul_eq_zero.1 hperp_orth).resolve_right (sq_pos_of_pos hx₀_pos).ne'
              exact hperp_ne (by rw [hc, hc0, zero_smul])
            have hfib := (fiber_volume_bounds hd hK hτ0 hτ hx₀).2 hperp_ne
            have hr_le : r ^ (d - 1) ≤ R ^ (d - 1) :=
              pow_le_pow_left₀ hr0.le (hr.2.trans hb_le) _
            calc ENNReal.ofReal (r ^ (d - 1)) *
                  volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S }
                ≤ ENNReal.ofReal (R ^ (d - 1)) *
                    ENNReal.ofReal ((10 / γ) * τ * ((28 / γ ^ 2) * τ / ‖η₀_perp‖) *
                      (2 * Real.sqrt (2 * τ)) ^ (d - 2)) :=
                  mul_le_mul' (ENNReal.ofReal_le_ofReal hr_le) hfib
              _ = ENNReal.ofReal (R ^ (d - 1) * ((10 / γ) * τ * ((28 / γ ^ 2) * τ / ‖η₀_perp‖) *
                    (2 * Real.sqrt (2 * τ)) ^ (d - 2))) :=
                  (ENNReal.ofReal_mul (by positivity)).symm
              _ ≤ ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2) / L) := by
                  apply ENNReal.ofReal_le_ofReal
                  have hinv_le : (1 : ℝ) / ‖η₀_perp‖ ≤ 6 * R * Real.sqrt (2 * τ) / L := by
                    rw [one_div, inv_le_comm₀ hperp_pos (by positivity)]
                    have : (6 * R * Real.sqrt (2 * τ) / L)⁻¹ =
                        L / (6 * R * Real.sqrt (2 * τ)) := by field_simp
                    rw [this]; exact hperp_lb
                  have hpow_step : Real.sqrt (2 * τ) * (2 * Real.sqrt (2 * τ)) ^ (d - 2) =
                      (1 / 2 : ℝ) * (2 * Real.sqrt (2 * τ)) ^ (d - 1) := by
                    have hsub : d - 1 = (d - 2) + 1 := by omega
                    rw [hsub, pow_succ]; ring
                  calc R ^ (d - 1) * ((10 / γ) * τ * ((28 / γ ^ 2) * τ / ‖η₀_perp‖) *
                        (2 * Real.sqrt (2 * τ)) ^ (d - 2))
                      = R ^ (d - 1) * (280 / γ ^ 3) * τ * τ *
                          (2 * Real.sqrt (2 * τ)) ^ (d - 2) * (1 / ‖η₀_perp‖) := by ring
                    _ ≤ R ^ (d - 1) * (280 / γ ^ 3) * τ * τ *
                          (2 * Real.sqrt (2 * τ)) ^ (d - 2) *
                          (6 * R * Real.sqrt (2 * τ) / L) := by gcongr
                    _ = R ^ (d - 1 + 1) * (1680 / γ ^ 3) *
                          (Real.sqrt (2 * τ) * (2 * Real.sqrt (2 * τ)) ^ (d - 2)) *
                          (τ * τ) / L := by rw [pow_succ]; ring
                    _ = R ^ d * (840 / γ ^ 3) *
                          (τ * (2 * Real.sqrt (2 * τ)) ^ (d - 1) * τ) / L := by
                          rw [Nat.sub_add_cancel hd, hpow_step]; ring
                    _ = R ^ d * (840 / γ ^ 3) *
                          ((2 * Real.sqrt 2) ^ (d - 1) * τ ^ (((d : ℝ) + 3) / 2)) / L := by
                          rw [hpow_tau]
                    _ ≤ C_ray * τ ^ (((d : ℝ) + 3) / 2) / L := by
                          dsimp [C_ray]
                          have h1 : R ^ d * (840 / γ ^ 3) *
                              ((2 * Real.sqrt 2) ^ (d - 1) * τ ^ (((d : ℝ) + 3) / 2)) =
                              R ^ d * (840 / γ ^ 3) * (2 * Real.sqrt 2) ^ (d - 1) *
                                τ ^ (((d : ℝ) + 3) / 2) := by ring
                          rw [h1]
                          gcongr; norm_num
          · have hr0 : 0 < r := by linarith [hr.1]
            have hem : { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } = ∅ :=
              Set.not_nonempty_iff_eq_empty.1 fun hne => hrI ⟨hr0, hne⟩
            rw [hem, measure_empty, mul_zero]; exact zero_le
        calc (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S })
            ≤ ∫⁻ r in Set.Icc a b, ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2) / L) :=
              hrestrict.trans (setLIntegral_mono' measurableSet_Icc hpt)
          _ = ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2) / L) * ENNReal.ofReal L := by
              rw [setLIntegral_const, Real.volume_Icc]
          _ = ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2) / L * L) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) := by
              rw [div_mul_cancel₀ _ hL_pos.ne']
    · have hzero : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } = 0 := by
        intro r hr
        have hem : { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } = ∅ :=
          Set.not_nonempty_iff_eq_empty.1 fun hne => hIne ⟨r, hr, hne⟩
        rw [hem, measure_empty, mul_zero]
      rw [setLIntegral_eq_zero measurableSet_Ioi hzero]
      exact zero_le
  calc (∫⁻ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            volume { x | (x, r • (w : EuclideanSpace ℝ (Fin d)) - x) ∈ S } ∂volume)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
      ≤ ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) ∂volume.toSphere :=
        lintegral_mono hradial
    _ = ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ := by
        rw [lintegral_const]
    _ = ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) *
          ((d : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [MeasureTheory.Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    _ ≤ ENNReal.ofReal (C_ray * τ ^ (((d : ℝ) + 3) / 2)) *
          ((d : ℝ≥0∞) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        gcongr; exact Metric.ball_subset_closedBall
    _ = ENNReal.ofReal (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp [nearPolarityConst, C_ray, R]
        ring

end Papers.arxiv_2607_28885
