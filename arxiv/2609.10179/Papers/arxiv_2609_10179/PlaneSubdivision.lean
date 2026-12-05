module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.EvoluteSegments
public import Papers.arxiv_2609_10179.EvoluteSeparation

/-!
# Plane Subdivisions, Junction Corrections, and Global Tangency Bound (`lem:global-tangency-count`)

Combines the four segmentwise tangency bounds `segBound` (`u_1..u_4`) with the internal division
junction corrections `junctionCorr` (`δ_1..δ_3`) across Cases A, B, and C (including the limiting
zero-initial-curvature case `k₀ = 0`) to establish the global evolute tangency upper bound
`totalTangentBound ≤ 3`, the three-tangency strip `x(0) ≤ q_x ≤ x(s_{2π})`, and the bound `≤ 2`
along the evolute locus itself.

## Main declarations

- **Configuration classification**: `IsCaseA`, `IsCaseB`, `IsCaseC`, `isCaseA_of_k0_eq_zero`,
  `isCaseA_or_isCaseB_or_isCaseC`.
- **Evolute tangency parameters & junction corrections**: `evoluteTangentParams`,
  `evoluteTangentParams_eq_stationarySet`, `junctionCorr`, `junctionCorr_eq_one_iff`,
  `junctionCorr_eq_zero_iff`, `junctionCorr_le_one`, `junctionCorr_zero_iff`,
  `junctionCorr_one_iff`, `junctionCorr_two_iff`.
- **Global tangency bound (`lem:global-tangency-count`)**: `totalTangentBound`,
  `evoluteTangentParams_ncard_add_sum_junctionCorr`,
  `evoluteTangentParams_ncard_le_totalTangentBound`, `totalTangentBound_nonneg`,
  `totalTangentBound_le_three`, `mem_strip_of_totalTangentBound_eq_three`,
  `totalTangentBound_evolute_le_two`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 3.1 (`L355-L438`).
- Appendix B.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

/-! ### 1. Cases A, B, and C of Relative Division-Point Positions -/

/-- Case A configuration of division points: `x_e(s_{π/2}) ≤ x_e(s_{2π})` and (when `k₀ > 0`)
`y_e(s_{3π/2}) ≤ y_e(s_0)`. -/
def IsCaseA (k₀ k : ℝ) : Prop :=
  evolute 0 0 k₀ k (divParam k₀ k 1) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 4) 0 ∧
    (0 < k₀ → evolute 0 0 k₀ k (divParam k₀ k 3) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 0) 1)

/-- Definitional unfolding of `IsCaseA`. -/
theorem isCaseA_def (k₀ k : ℝ) :
    IsCaseA k₀ k =
      (evolute 0 0 k₀ k (divParam k₀ k 1) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 4) 0 ∧
        (0 < k₀ →
          evolute 0 0 k₀ k (divParam k₀ k 3) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 0) 1)) := by rfl

/-- Case B configuration of division points (`k₀ > 0`): `x_e(s_{2π}) ≤ x_e(s_{π/2})` and
`y_e(s_0) ≤ y_e(s_{3π/2})`. -/
def IsCaseB (k₀ k : ℝ) : Prop :=
  0 < k₀ ∧
    evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 1) 0 ∧
    evolute 0 0 k₀ k (divParam k₀ k 0) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 3) 1

/-- Definitional unfolding of `IsCaseB`. -/
theorem isCaseB_def (k₀ k : ℝ) :
    IsCaseB k₀ k =
      (0 < k₀ ∧
        evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 1) 0 ∧
        evolute 0 0 k₀ k (divParam k₀ k 0) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 3) 1) := by rfl

/-- Case C configuration of division points (`k₀ > 0`): `x_e(s_{2π}) ≤ x_e(s_{π/2})` and
`y_e(s_{3π/2}) ≤ y_e(s_0)`. -/
def IsCaseC (k₀ k : ℝ) : Prop :=
  0 < k₀ ∧
    evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 1) 0 ∧
    evolute 0 0 k₀ k (divParam k₀ k 3) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 0) 1

/-- Definitional unfolding of `IsCaseC`. -/
theorem isCaseC_def (k₀ k : ℝ) :
    IsCaseC k₀ k =
      (0 < k₀ ∧
        evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 1) 0 ∧
        evolute 0 0 k₀ k (divParam k₀ k 3) 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 0) 1) := by rfl

/-- Zero initial curvature (`k₀ = 0`, `k > 0`) always lies in limiting Case A. -/
theorem isCaseA_of_k0_eq_zero {k : ℝ} (hk : 0 < k) : IsCaseA 0 k :=
  ⟨(divX_one_lt_four_of_k0_eq_zero hk).le, fun hk₀ ↦ absurd hk₀ (lt_irrefl 0)⟩

/-- Every normalized clothoid (`0 ≤ k₀`, `0 < k`) falls into Case A, Case B, or Case C. -/
theorem isCaseA_or_isCaseB_or_isCaseC {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) :
    IsCaseA k₀ k ∨ IsCaseB k₀ k ∨ IsCaseC k₀ k := by
  rcases eq_or_lt_of_le hk₀ with rfl | hk₀_pos
  · exact Or.inl (isCaseA_of_k0_eq_zero hk)
  · rcases le_total (evolute 0 0 k₀ k (divParam k₀ k 1) 0)
      (evolute 0 0 k₀ k (divParam k₀ k 4) 0) with hx | hx
    · exact Or.inl ⟨hx, fun _ ↦ (divY_three_lt_zero_of_divX_one_le_four hk₀_pos hk hx).le⟩
    · rcases le_total (evolute 0 0 k₀ k (divParam k₀ k 0) 1)
        (evolute 0 0 k₀ k (divParam k₀ k 3) 1) with hy | hy
      · exact Or.inr (Or.inl ⟨hk₀_pos, hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hk₀_pos, hx, hy⟩)

/-! ### 2. Evolute Tangency Set, Junction Corrections, and Inclusion-Exclusion -/

/-- Set of parameters `s ∈ [0, s_{2π}]` whose evolute tangent line passes through `q`. -/
noncomputable def evoluteTangentParams (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {s ∈ Set.Icc 0 (sTwoPi k₀ k) | onEvoluteTangent 0 0 k₀ k s q}

/-- Definitional unfolding of `evoluteTangentParams`. -/
theorem evoluteTangentParams_def (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    evoluteTangentParams k₀ k q =
      {s ∈ Set.Icc 0 (sTwoPi k₀ k) | onEvoluteTangent 0 0 k₀ k s q} := by rfl

@[simp]
theorem mem_evoluteTangentParams_iff {k₀ k s : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    s ∈ evoluteTangentParams k₀ k q ↔
      s ∈ Set.Icc 0 (sTwoPi k₀ k) ∧ onEvoluteTangent 0 0 k₀ k s q := by rfl

/-- `evoluteTangentParams k₀ k q` coincides with `stationarySet 0 0 k₀ k q (sTwoPi k₀ k)`. -/
theorem evoluteTangentParams_eq_stationarySet (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    evoluteTangentParams k₀ k q = stationarySet 0 0 k₀ k q (sTwoPi k₀ k) := by
  ext s
  simp [mem_evoluteTangentParams_iff, mem_stationarySet_iff,
    onEvoluteTangent_iff_sqDistDeriv_eq_zero]

/-- Finiteness of `evoluteTangentParams k₀ k q` when `0 < k`. -/
theorem finite_evoluteTangentParams {k₀ k : ℝ} (hk : 0 < k) (q : EuclideanSpace ℝ (Fin 2)) :
    (evoluteTangentParams k₀ k q).Finite := by
  rw [evoluteTangentParams_eq_stationarySet]
  exact finite_stationarySet 0 q 0 k₀ k (sTwoPi k₀ k) hk.ne'

/-- Junction correction `δ_j(q) ∈ {0, 1}` (`j : Fin 3`, corresponding to `s_{π/2}, s_π, s_{3π/2}`),
recording whether `q` lies on the evolute tangent line at the internal division point
`divParam k₀ k j.succ.castSucc`. -/
noncomputable def junctionCorr (k₀ k : ℝ) (j : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) : ℕ := by
  classical exact if onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q then 1 else 0

/-- `junctionCorr k₀ k j q = 1` iff `q` lies on the evolute tangent at division point `j + 1`. -/
@[simp]
theorem junctionCorr_eq_one_iff (k₀ k : ℝ) (j : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) :
    junctionCorr k₀ k j q = 1 ↔ onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q := by
  dsimp only [junctionCorr]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hp ↦ absurd hp h⟩

/-- `junctionCorr k₀ k j q = 0` iff `q` misses the evolute tangent at division point `j + 1`. -/
@[simp]
theorem junctionCorr_eq_zero_iff (k₀ k : ℝ) (j : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) :
    junctionCorr k₀ k j q = 0 ↔
      ¬ onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q := by
  dsimp only [junctionCorr]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `junctionCorr k₀ k j q` is at most `1`. -/
theorem junctionCorr_le_one (k₀ k : ℝ) (j : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) :
    junctionCorr k₀ k j q ≤ 1 := by
  dsimp only [junctionCorr]; split_ifs <;> omega

private lemma curvature_divParam_succ_pos {k₀ k : ℝ} (hk : 0 < k) (j : Fin 3) :
    0 < curvature k₀ k (divParam k₀ k j.succ.castSucc) := by
  rw [divParam_def]
  have hangle_pos : 0 < divAngle j.succ.castSucc := by
    rw [divAngle_def]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j.1)) (half_pos Real.pi_pos)
  exact curvature_sAlpha_pos hk
    (add_pos_of_nonneg_of_pos (sq_nonneg k₀) (mul_pos (mul_pos two_pos hk) hangle_pos))

private lemma angle_divParam_succ_eq {k₀ k : ℝ} (hk : 0 < k) (j : Fin 3) :
    angle 0 k₀ k (divParam k₀ k j.succ.castSucc) = divAngle j.succ.castSucc := by
  rw [divParam_def]
  have hangle_nn : 0 ≤ divAngle j.succ.castSucc := by
    rw [divAngle_def]
    exact mul_nonneg (Nat.cast_nonneg _) (half_pos Real.pi_pos).le
  exact angle_sAlpha hk
    (add_nonneg (sq_nonneg k₀) (mul_nonneg (mul_nonneg two_pos.le hk.le) hangle_nn))

private lemma onEvoluteTangent_divParam_succ_iff_inner {k₀ k : ℝ} (hk : 0 < k) (j : Fin 3)
    (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q ↔
      ⟪q - evolute 0 0 k₀ k (divParam k₀ k j.succ.castSucc),
        unitTan (divAngle j.succ.castSucc)⟫_ℝ = 0 := by
  have hκ := (curvature_divParam_succ_pos (k₀ := k₀) hk j).ne'
  rw [onEvoluteTangent_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h, angle_divParam_succ_eq hk j]
  refine ⟨?_, fun h0 ↦ ⟨⟪q - evolute 0 0 k₀ k (divParam k₀ k j.succ.castSucc),
    unitNorm (divAngle j.succ.castSucc)⟫_ℝ, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_left, inner_unitNorm_unitTan, mul_zero]
  · have hexp := eq_inner_unitTan_smul_add_inner_unitNorm_smul
      (q - evolute 0 0 k₀ k (divParam k₀ k j.succ.castSucc)) (divAngle j.succ.castSucc)
    rw [h0, zero_smul, zero_add] at hexp
    rw [← hexp]; abel

/-- First internal junction tangency (`s_{π/2}`) holds iff `q 1 = y_e(s_{π/2})`. -/
theorem junctionCorr_zero_iff {k₀ k : ℝ} (hk : 0 < k) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 k₀ k (divParam k₀ k 1) q ↔
      q 1 = evolute 0 0 k₀ k (divParam k₀ k 1) 1 := by
  have h := onEvoluteTangent_divParam_succ_iff_inner (k₀ := k₀) hk 0 q
  rw [show (0 : Fin 3).succ.castSucc = (1 : Fin 5) from rfl] at h
  rw [h, divAngle_one, ← vec2_eta (q - evolute 0 0 k₀ k (divParam k₀ k 1)), unitTan_def]
  simp only [PiLp.sub_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, inner_vec2]
  constructor <;> intro h1 <;> linarith

/-- Second internal junction tangency (`s_π`) holds iff `q 0 = x_e(s_π)`. -/
theorem junctionCorr_one_iff {k₀ k : ℝ} (hk : 0 < k) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 k₀ k (divParam k₀ k 2) q ↔
      q 0 = evolute 0 0 k₀ k (divParam k₀ k 2) 0 := by
  have h := onEvoluteTangent_divParam_succ_iff_inner (k₀ := k₀) hk 1 q
  rw [show (1 : Fin 3).succ.castSucc = (2 : Fin 5) from rfl] at h
  rw [h, divAngle_two, ← vec2_eta (q - evolute 0 0 k₀ k (divParam k₀ k 2)), unitTan_def]
  simp only [PiLp.sub_apply, Real.cos_pi, Real.sin_pi, inner_vec2]
  constructor <;> intro h1 <;> linarith

/-- Third internal junction tangency (`s_{3π/2}`) holds iff `q 1 = y_e(s_{3π/2})`. -/
theorem junctionCorr_two_iff {k₀ k : ℝ} (hk : 0 < k) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 k₀ k (divParam k₀ k 3) q ↔
      q 1 = evolute 0 0 k₀ k (divParam k₀ k 3) 1 := by
  have h := onEvoluteTangent_divParam_succ_iff_inner (k₀ := k₀) hk 2 q
  rw [show (2 : Fin 3).succ.castSucc = (3 : Fin 5) from rfl] at h
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [h, divAngle_three, ← vec2_eta (q - evolute 0 0 k₀ k (divParam k₀ k 3)), unitTan_def]
  simp only [PiLp.sub_apply, hcos, hsin, inner_vec2]
  constructor <;> intro h1 <;> linarith

/-- Global tangency upper bound `\widehat{N}(q) = ∑_{i=1}^4 u_i(q) - ∑_{j=1}^3 δ_j(q)`
(`eq:total-tangent-bound`), valued in `ℤ` to avoid truncated subtraction. -/
noncomputable def totalTangentBound (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  (∑ i : Fin 4, (segBound k₀ k i q : ℤ)) - ∑ j : Fin 3, (junctionCorr k₀ k j q : ℤ)

/-- Definitional unfolding of `totalTangentBound`. -/
theorem totalTangentBound_def (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    totalTangentBound k₀ k q =
      (∑ i : Fin 4, (segBound k₀ k i q : ℤ)) - ∑ j : Fin 3, (junctionCorr k₀ k j q : ℤ) := by rfl

private lemma segTangentParams_inter_succ_ncard {k₀ k : ℝ} (hk : 0 < k) (j : Fin 3)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (segTangentParams k₀ k ⟨j.1, by omega⟩ q ∩
      segTangentParams k₀ k ⟨j.1 + 1, by omega⟩ q).ncard = junctionCorr k₀ k j q := by
  classical
  have hinter : segTangentParams k₀ k ⟨j.1, by omega⟩ q ∩
      segTangentParams k₀ k ⟨j.1 + 1, by omega⟩ q =
      if onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q then
        {divParam k₀ k j.succ.castSucc}
      else ∅ := by
    ext s
    simp only [Set.mem_inter_iff, mem_segTangentParams_iff]
    have hseg := Set.ext_iff.mp (segInterval_inter_succ (k₀ := k₀) hk j) s
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hseg
    have hsucc : (⟨j.1 + 1, by omega⟩ : Fin 5) = j.succ.castSucc := Fin.ext rfl
    rw [hsucc] at hseg
    split_ifs with htan
    · simp only [Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hs1, _⟩, ⟨hs2, _⟩⟩ ↦ hseg.mp ⟨hs1, hs2⟩,
        fun hs ↦ ⟨⟨(hseg.mpr hs).1, hs ▸ htan⟩, ⟨(hseg.mpr hs).2, hs ▸ htan⟩⟩⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hs1, ht1⟩, ⟨hs2, _⟩⟩
      exact htan (hseg.mp ⟨hs1, hs2⟩ ▸ ht1)
  rw [hinter]
  by_cases htan : onEvoluteTangent 0 0 k₀ k (divParam k₀ k j.succ.castSucc) q
  · simp only [htan, ↓reduceIte, Set.ncard_singleton, (junctionCorr_eq_one_iff k₀ k j q).mpr htan]
  · simp only [htan, ↓reduceIte, Set.ncard_empty, (junctionCorr_eq_zero_iff k₀ k j q).mpr htan]

private lemma segTangentParams_inter_eq_empty {k₀ k : ℝ} (hk : 0 < k) {i j : Fin 4}
    (hij : i.1 + 1 < j.1) (q : EuclideanSpace ℝ (Fin 2)) :
    segTangentParams k₀ k i q ∩ segTangentParams k₀ k j q = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rw [← segInterval_inter_eq_empty (k₀ := k₀) hk hij]
  exact fun s ⟨hs1, hs2⟩ ↦ ⟨(mem_segTangentParams_iff.mp hs1).1,
    (mem_segTangentParams_iff.mp hs2).1⟩

/-- Exact chain inclusion-exclusion identity across the four evolute segments. -/
theorem evoluteTangentParams_ncard_add_sum_junctionCorr {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (evoluteTangentParams k₀ k q).ncard + ∑ j : Fin 3, junctionCorr k₀ k j q =
      ∑ i : Fin 4, (segTangentParams k₀ k i q).ncard := by
  let S := fun i : Fin 4 ↦ segTangentParams k₀ k i q
  have hfin : ∀ i : Fin 4, (S i).Finite := fun i ↦ segTangentParams_finite hk₀ hk i q
  have hunion : evoluteTangentParams k₀ k q = ((S 0 ∪ S 1) ∪ S 2) ∪ S 3 := by
    ext s
    rw [mem_evoluteTangentParams_iff, ← iUnion_segInterval hk₀ hk]
    simp only [Set.mem_iUnion, Set.mem_union, S, mem_segTangentParams_iff, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false]
    tauto
  have h02 : S 0 ∩ S 2 = ∅ := segTangentParams_inter_eq_empty hk (by decide) q
  have h03 : S 0 ∩ S 3 = ∅ := segTangentParams_inter_eq_empty hk (by decide) q
  have h13 : S 1 ∩ S 3 = ∅ := segTangentParams_inter_eq_empty hk (by decide) q
  have hu01 := Set.ncard_union_add_ncard_inter (S 0) (S 1) (hfin 0) (hfin 1)
  have hu012 := Set.ncard_union_add_ncard_inter (S 0 ∪ S 1) (S 2) ((hfin 0).union (hfin 1)) (hfin 2)
  have hu0123 := Set.ncard_union_add_ncard_inter ((S 0 ∪ S 1) ∪ S 2) (S 3)
    (((hfin 0).union (hfin 1)).union (hfin 2)) (hfin 3)
  have hi12 : (S 0 ∪ S 1) ∩ S 2 = S 1 ∩ S 2 := by
    rw [Set.union_inter_distrib_right, h02, Set.empty_union]
  have hi23 : ((S 0 ∪ S 1) ∪ S 2) ∩ S 3 = S 2 ∩ S 3 := by
    rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right, h03, h13, Set.empty_union,
      Set.empty_union]
  rw [hi12] at hu012
  rw [hi23] at hu0123
  have hj0 := segTangentParams_inter_succ_ncard (k₀ := k₀) hk 0 q
  have hj1 := segTangentParams_inter_succ_ncard (k₀ := k₀) hk 1 q
  have hj2 := segTangentParams_inter_succ_ncard (k₀ := k₀) hk 2 q
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  change (evoluteTangentParams k₀ k q).ncard +
      (junctionCorr k₀ k 0 q + junctionCorr k₀ k 1 q + junctionCorr k₀ k 2 q) =
    (S 0).ncard + (S 1).ncard + (S 2).ncard + (S 3).ncard
  rw [hunion]
  change (S 0 ∩ S 1).ncard = junctionCorr k₀ k 0 q at hj0
  change (S 1 ∩ S 2).ncard = junctionCorr k₀ k 1 q at hj1
  change (S 2 ∩ S 3).ncard = junctionCorr k₀ k 2 q at hj2
  omega

/-- The actual number `N(q)` of evolute tangents through `q` never exceeds `\widehat{N}(q)`
(`eq:total-tangent-bound`). -/
theorem evoluteTangentParams_ncard_le_totalTangentBound {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ((evoluteTangentParams k₀ k q).ncard : ℤ) ≤ totalTangentBound k₀ k q := by
  have hchain := evoluteTangentParams_ncard_add_sum_junctionCorr hk₀ hk q
  have hle : ∑ i : Fin 4, (segTangentParams k₀ k i q).ncard ≤ ∑ i : Fin 4, segBound k₀ k i q :=
    Finset.sum_le_sum fun i _ ↦ segTangentParams_ncard_le_segBound hk₀ hk i q
  rw [totalTangentBound_def]
  have h1 : ((evoluteTangentParams k₀ k q).ncard : ℤ) +
      ∑ j : Fin 3, (junctionCorr k₀ k j q : ℤ) ≤ ∑ i : Fin 4, (segBound k₀ k i q : ℤ) := by
    exact_mod_cast hchain.trans_le hle
  linarith

/-- Nonnegativity of `totalTangentBound k₀ k q`. -/
theorem totalTangentBound_nonneg {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ totalTangentBound k₀ k q :=
  le_trans (Nat.cast_nonneg _) (evoluteTangentParams_ncard_le_totalTangentBound hk₀ hk q)

/-! ### 3. Segmentwise Region Barriers and Global Tangency Bound (`lem:global-tangency-count`) -/

private lemma bwdGraphFn_lt_bwdMaxY {k₀ k x : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) {i : Fin 4}
    (hi : 0 < k₀ ∨ i ≠ 0) (hx : x ∈ Set.Ioo 0 (bwdMaxX k₀ k i)) :
    bwdGraphFn k₀ k i x < bwdMaxY k₀ k i := by
  have hf := isTangencyGraph_bwdGraphFn hk₀ hk i
  rw [← WithBot.coe_zero] at hf
  have htend := tendsto_bwdGraphFn_right hk₀ hk hi
  set M := bwdMaxX k₀ k i
  let x' := (x + M) / 2
  have hx'_mem : x' ∈ Set.Ioo 0 M := ⟨by dsimp [x']; linarith [hx.1, hx.2],
    by dsimp [x']; linarith [hx.1, hx.2]⟩
  have hlt1 : bwdGraphFn k₀ k i x < bwdGraphFn k₀ k i x' :=
    hf.strictMonoOn (by rw [openInterval_coe]; exact hx) (by rw [openInterval_coe]; exact hx'_mem)
      (by dsimp [x']; linarith [hx.2])
  have hle2 : bwdGraphFn k₀ k i x' ≤ bwdMaxY k₀ k i := by
    have : (𝓝[<] M).NeBot := nhdsLT_neBot M
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    rw [Filter.EventuallyLE, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hx'_mem.2] with t ht1 ht2
    exact (hf.strictMonoOn (by rw [openInterval_coe]; exact hx'_mem)
      (by rw [openInterval_coe]; exact ⟨hx'_mem.1.trans ht1, ht2⟩) ht1).le
  exact hlt1.trans_le hle2

private lemma convexExtension_bwdGraphFn_lt_bwdMaxY {k₀ k x : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) (hx : x < bwdMaxX k₀ k i) :
    convexExtension 0 (bwdGraphFn k₀ k i) x < bwdMaxY k₀ k i := by
  by_cases hx0 : x ≤ 0
  · rw [convexExtension_of_le _ hx0]
    exact bwdMaxY_pos hk hi
  · push Not at hx0
    rw [convexExtension_of_lt _ hx0]
    exact bwdGraphFn_lt_bwdMaxY hk₀ hk hi ⟨hx0, hx⟩

private lemma segBound_zero_eq_zero_of_neg_x_lt_y1 {k₀ k : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hx : q 0 < 0)
    (hy : q 1 < evolute 0 0 k₀ k (divParam k₀ k 1) 1) : segBound k₀ k 0 q = 0 := by
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h
  rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero, vec2_one]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_zero_eq_zero_of_ge_x1_gt_y1 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : evolute 0 0 k₀ k (divParam k₀ k 1) 0 ≤ q 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 1) 1 < q 1) : segBound k₀ k 0 q = 0 := by
  have hx1_pos : 0 < evolute 0 0 k₀ k (divParam k₀ k 1) 0 := divX_pos hk₀ hk (by decide)
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ?_) h
  rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero, vec2_one,
    convexExtension_of_le _ (show evolute 0 0 k₀ k (divParam k₀ k 1) 0 - q 0 ≤ 0 by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_zero_eq_zero_of_ge_x4_ge_y4 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ q 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 4) 1 ≤ q 1) : segBound k₀ k 0 q = 0 := by
  have hy14 := divY_one_lt_four (k₀ := k₀) hk
  by_cases hx1 : evolute 0 0 k₀ k (divParam k₀ k 1) 0 ≤ q 0
  · exact segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk hx1 (hy14.trans_le hy)
  · push Not at hx1
    have hx4_pos : 0 < evolute 0 0 k₀ k (divParam k₀ k 4) 0 := divX_pos hk₀ hk (by decide)
    set x₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 0
    set x₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 0
    set y₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 1
    set y₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 1
    have hp4_mem : x₁ - x₄ ∈ Set.Ioo 0 (bwdMaxX k₀ k 0) := by
      rw [bwdMaxX_zero]; exact ⟨by linarith, by linarith⟩
    obtain ⟨α, hα, hαx, hαy⟩ := exists_divAngle_Ioo_bwdGraphFn hk₀ hk 0 hp4_mem
    rw [show (0 : Fin 4).castSucc = 0 from rfl, show (0 : Fin 4).succ = 1 from rfl,
      divAngle_zero, divAngle_one] at hα
    rw [bwdFrame_zero, vec2_zero] at hαx
    rw [bwdFrame_zero, vec2_one] at hαy
    have hsep := evolute_four_above_seg0 (k₀ := k₀) hk hα.1 hα.2 (by linarith)
    have hf0 := isTangencyGraph_bwdGraphFn hk₀ hk 0
    rw [← WithBot.coe_zero] at hf0
    have hf_le : bwdGraphFn k₀ k 0 (x₁ - q 0) ≤ bwdGraphFn k₀ k 0 (x₁ - x₄) := by
      rcases eq_or_lt_of_le hx with hxeq | hxlt
      · rw [← hxeq]
      · exact (hf0.strictMonoOn
          (by rw [openInterval_coe, bwdMaxX_zero]; exact ⟨by linarith, by linarith⟩)
          (by rw [openInterval_coe]; exact hp4_mem) (by linarith)).le
    rw [segBound_def]; dsimp only
    refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ?_) h
    rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero, vec2_one,
      convexExtension_of_lt _ (show 0 < x₁ - q 0 by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma segBound_zero_eq_zero_of_ge_x4_gt_y4 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ q 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 4) 1 < q 1) : segBound k₀ k 0 q = 0 :=
  segBound_zero_eq_zero_of_ge_x4_ge_y4 hk₀ hk hx hy.le

private lemma segBound_zero_eq_two_imp {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (h : segBound k₀ k 0 q = 2) :
    0 ≤ q 0 ∧ q 0 < evolute 0 0 k₀ k (divParam k₀ k 1) 0 ∧
      evolute 0 0 k₀ k (divParam k₀ k 1) 1 ≤ q 1 := by
  have hx1_pos : 0 < evolute 0 0 k₀ k (divParam k₀ k 1) 0 := divX_pos hk₀ hk (by decide)
  rw [segBound_def] at h; dsimp only at h
  split_ifs at h with h0 h2 <;> try exact absurd h (by decide)
  rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero, vec2_one] at h2
  rcases h2 with ⟨hp0, hpM, hp1, _⟩ | ⟨hpM, hp1, _⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith⟩

private lemma segBound_one_eq_zero_of_gt_x2_lt_y1 {k₀ k : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hx : evolute 0 0 k₀ k (divParam k₀ k 2) 0 < q 0)
    (hy : q 1 < evolute 0 0 k₀ k (divParam k₀ k 1) 1) : segBound k₀ k 1 q = 0 := by
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h
  rw [bwdMaxX_one, bwdFrame_one, vec2_zero, vec2_one]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_one_eq_zero_of_lt_x2_ge_y2 {k₀ k : ℝ} (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : q 0 < evolute 0 0 k₀ k (divParam k₀ k 2) 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 2) 1 ≤ q 1) : segBound k₀ k 1 q = 0 := by
  have hy12 := divY_one_lt_two (k₀ := k₀) hk
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ?_) h
  rw [bwdMaxX_one, bwdFrame_one, vec2_zero, vec2_one,
    convexExtension_of_le _ (show evolute 0 0 k₀ k (divParam k₀ k 2) 1 - q 1 ≤ 0 by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_one_eq_zero_of_le_x1_gt_y1 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : q 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 1) 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 1) 1 < q 1) : segBound k₀ k 1 q = 0 := by
  have hp0_lt : (bwdFrame k₀ k 1 q) 0 < bwdMaxX k₀ k 1 := by
    rw [bwdMaxX_one, bwdFrame_one, vec2_zero]; linarith
  have hlt := convexExtension_bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 1) (Or.inr (by decide)) hp0_lt
  rw [bwdMaxY_one] at hlt
  have hp1_eq : (bwdFrame k₀ k 1 q) 1 = evolute 0 0 k₀ k (divParam k₀ k 2) 0 - q 0 := by
    rw [bwdFrame_one, vec2_one]
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hp0_lt, by linarith⟩) h

private lemma segBound_one_eq_two_imp {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (h : segBound k₀ k 1 q = 2) :
    evolute 0 0 k₀ k (divParam k₀ k 1) 0 < q 0 ∧
      q 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 2) 0 ∧
      evolute 0 0 k₀ k (divParam k₀ k 1) 1 ≤ q 1 ∧
      q 1 < evolute 0 0 k₀ k (divParam k₀ k 2) 1 := by
  rw [segBound_def] at h; dsimp only at h
  split_ifs at h with h0 h2 <;> try exact absurd h (by decide)
  rcases h2 with ⟨hp0, hpM, hp1, hpf⟩ | ⟨hpM, hp1, h00 | hpY⟩
  · have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 1) (Or.inr (by decide)) ⟨hp0, hpM⟩
    simp only [bwdMaxX_one, bwdFrame_one, vec2_zero] at hp0 hpM
    simp only [bwdMaxY_one, bwdFrame_one, vec2_zero, vec2_one] at hp1 hpf hfY
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact absurd h00.1 (by decide)
  · simp only [bwdMaxX_one, bwdMaxY_one, bwdFrame_one, vec2_zero, vec2_one] at hpM hp1 hpY
    have hy12 := divY_one_lt_two (k₀ := k₀) hk
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma segBound_two_eq_zero_of_lt_x2_le_y2 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : q 0 < evolute 0 0 k₀ k (divParam k₀ k 2) 0)
    (hy : q 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 2) 1) : segBound k₀ k 2 q = 0 := by
  have hp0_lt : (bwdFrame k₀ k 2 q) 0 < bwdMaxX k₀ k 2 := by
    rw [bwdMaxX_two, bwdFrame_two, vec2_zero]; linarith
  have hlt := convexExtension_bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 2) (Or.inr (by decide)) hp0_lt
  rw [bwdMaxY_two] at hlt
  have hp1_eq : (bwdFrame k₀ k 2 q) 1 = evolute 0 0 k₀ k (divParam k₀ k 3) 1 - q 1 := by
    rw [bwdFrame_two, vec2_one]
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hp0_lt, by linarith⟩) h

private lemma segBound_two_eq_zero_of_le_x3_lt_y3 {k₀ k : ℝ} (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : q 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 3) 0)
    (hy : q 1 < evolute 0 0 k₀ k (divParam k₀ k 3) 1) : segBound k₀ k 2 q = 0 := by
  have hx32 := divX_three_lt_two (k₀ := k₀) hk
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ?_) h
  rw [bwdMaxX_two, bwdFrame_two, vec2_zero, vec2_one,
    convexExtension_of_le _ (show q 0 - evolute 0 0 k₀ k (divParam k₀ k 3) 0 ≤ 0 by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_two_eq_zero_of_gt_x2_gt_y3 {k₀ k : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hx : evolute 0 0 k₀ k (divParam k₀ k 2) 0 < q 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 3) 1 < q 1) : segBound k₀ k 2 q = 0 := by
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h
  rw [bwdMaxX_two, bwdFrame_two, vec2_zero, vec2_one]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_two_eq_two_imp {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (h : segBound k₀ k 2 q = 2) :
    evolute 0 0 k₀ k (divParam k₀ k 3) 0 < q 0 ∧
      q 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 2) 0 ∧
      evolute 0 0 k₀ k (divParam k₀ k 2) 1 < q 1 ∧
      q 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 3) 1 := by
  rw [segBound_def] at h; dsimp only at h
  split_ifs at h with h0 h2 <;> try exact absurd h (by decide)
  rcases h2 with ⟨hp0, hpM, hp1, hpf⟩ | ⟨hpM, hp1, h00 | hpY⟩
  · have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 2) (Or.inr (by decide)) ⟨hp0, hpM⟩
    simp only [bwdMaxX_two, bwdFrame_two, vec2_zero] at hp0 hpM
    simp only [bwdMaxY_two, bwdFrame_two, vec2_zero, vec2_one] at hp1 hpf hfY
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact absurd h00.1 (by decide)
  · simp only [bwdMaxX_two, bwdMaxY_two, bwdFrame_two, vec2_zero, vec2_one] at hpM hp1 hpY
    have hx32 := divX_three_lt_two (k₀ := k₀) hk
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma segBound_three_eq_zero_of_gt_x4_le_y4 {k₀ k : ℝ} (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : evolute 0 0 k₀ k (divParam k₀ k 4) 0 < q 0)
    (hy : q 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 4) 1) : segBound k₀ k 3 q = 0 := by
  have hy43 := divY_four_lt_three (k₀ := k₀) hk
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ?_) h
  rw [bwdMaxX_three, bwdFrame_three, vec2_zero, vec2_one,
    convexExtension_of_le _ (show q 1 - evolute 0 0 k₀ k (divParam k₀ k 4) 1 ≤ 0 by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_three_eq_zero_of_ge_x3_lt_y3 {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (hx : evolute 0 0 k₀ k (divParam k₀ k 3) 0 ≤ q 0)
    (hy : q 1 < evolute 0 0 k₀ k (divParam k₀ k 3) 1) : segBound k₀ k 3 q = 0 := by
  have hp0_lt : (bwdFrame k₀ k 3 q) 0 < bwdMaxX k₀ k 3 := by
    rw [bwdMaxX_three, bwdFrame_three, vec2_zero]; linarith
  have hlt := convexExtension_bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 3) (Or.inr (by decide)) hp0_lt
  rw [bwdMaxY_three] at hlt
  have hp1_eq : (bwdFrame k₀ k 3 q) 1 = q 0 - evolute 0 0 k₀ k (divParam k₀ k 4) 0 := by
    rw [bwdFrame_three, vec2_one]
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hp0_lt, by linarith⟩) h

private lemma segBound_three_eq_zero_of_lt_x4_gt_y3 {k₀ k : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hx : q 0 < evolute 0 0 k₀ k (divParam k₀ k 4) 0)
    (hy : evolute 0 0 k₀ k (divParam k₀ k 3) 1 < q 1) : segBound k₀ k 3 q = 0 := by
  rw [segBound_def]; dsimp only
  refine ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h
  rw [bwdMaxX_three, bwdFrame_three, vec2_zero, vec2_one]
  exact ⟨by linarith, by linarith⟩

private lemma segBound_three_eq_two_imp {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (h : segBound k₀ k 3 q = 2) :
    evolute 0 0 k₀ k (divParam k₀ k 4) 0 ≤ q 0 ∧
      q 0 < evolute 0 0 k₀ k (divParam k₀ k 3) 0 ∧
      evolute 0 0 k₀ k (divParam k₀ k 4) 1 < q 1 ∧
      q 1 ≤ evolute 0 0 k₀ k (divParam k₀ k 3) 1 := by
  rw [segBound_def] at h; dsimp only at h
  split_ifs at h with h0 h2 <;> try exact absurd h (by decide)
  rcases h2 with ⟨hp0, hpM, hp1, hpf⟩ | ⟨hpM, hp1, h00 | hpY⟩
  · have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 3) (Or.inr (by decide)) ⟨hp0, hpM⟩
    simp only [bwdMaxX_three, bwdFrame_three, vec2_zero] at hp0 hpM
    simp only [bwdMaxY_three, bwdFrame_three, vec2_zero, vec2_one] at hp1 hpf hfY
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact absurd h00.1 (by decide)
  · simp only [bwdMaxX_three, bwdMaxY_three, bwdFrame_three, vec2_zero, vec2_one] at hpM hp1 hpY
    have hy43 := divY_four_lt_three (k₀ := k₀) hk
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma segBound_ne_two_le_one {k₀ k : ℝ} {i : Fin 4} {q : EuclideanSpace ℝ (Fin 2)}
    (h : segBound k₀ k i q ≠ 2) : segBound k₀ k i q ≤ 1 := by
  have hle := segBound_le_two k₀ k i q
  omega

private lemma junctionCorr_eq_one_of_zero {k₀ k : ℝ} (hk : 0 < k) {q : EuclideanSpace ℝ (Fin 2)}
    (hy : q 1 = evolute 0 0 k₀ k (divParam k₀ k 1) 1) : junctionCorr k₀ k 0 q = 1 := by
  rw [junctionCorr_eq_one_iff, show (0 : Fin 3).succ.castSucc = (1 : Fin 5) from rfl,
    junctionCorr_zero_iff hk]
  exact hy

private lemma junctionCorr_eq_one_of_one {k₀ k : ℝ} (hk : 0 < k) {q : EuclideanSpace ℝ (Fin 2)}
    (hx : q 0 = evolute 0 0 k₀ k (divParam k₀ k 2) 0) : junctionCorr k₀ k 1 q = 1 := by
  rw [junctionCorr_eq_one_iff, show (1 : Fin 3).succ.castSucc = (2 : Fin 5) from rfl,
    junctionCorr_one_iff hk]
  exact hx

private lemma junctionCorr_eq_one_of_two {k₀ k : ℝ} (hk : 0 < k) {q : EuclideanSpace ℝ (Fin 2)}
    (hy : q 1 = evolute 0 0 k₀ k (divParam k₀ k 3) 1) : junctionCorr k₀ k 2 q = 1 := by
  rw [junctionCorr_eq_one_iff, show (2 : Fin 3).succ.castSucc = (3 : Fin 5) from rfl,
    junctionCorr_two_iff hk]
  exact hy

/-- Core global tangency theorem: `\widehat{N}(q) ≤ 3` everywhere on `ℝ²`, and `\widehat{N}(q) = 3`
forces `0 ≤ q 0 ≤ x_e(s_{2π})`. -/
private lemma totalTangentBound_bound_and_strip {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) :
    totalTangentBound k₀ k q ≤ 3 ∧
      (totalTangentBound k₀ k q = 3 →
        0 ≤ q 0 ∧ q 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 4) 0) := by
  set x₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 0
  set x₂ := evolute 0 0 k₀ k (divParam k₀ k 2) 0
  set x₃ := evolute 0 0 k₀ k (divParam k₀ k 3) 0
  set x₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 0
  set y₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 1
  set y₂ := evolute 0 0 k₀ k (divParam k₀ k 2) 1
  set y₃ := evolute 0 0 k₀ k (divParam k₀ k 3) 1
  set y₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 1
  have hx1_pos : 0 < x₁ := divX_pos hk₀ hk (by decide)
  have hx4_pos : 0 < x₄ := divX_pos hk₀ hk (by decide)
  have hx13 : x₁ < x₃ := divX_one_lt_three hk
  have hx43 : x₄ < x₃ := divX_four_lt_three hk
  have hx32 : x₃ < x₂ := divX_three_lt_two hk
  have hy12 : y₁ < y₂ := divY_one_lt_two hk
  have hy24 : y₂ < y₄ := divY_two_lt_four hk
  have hy43 : y₄ < y₃ := divY_four_lt_three hk
  have hu0_le2 := segBound_le_two k₀ k 0 q
  have hu1_le2 := segBound_le_two k₀ k 1 q
  have hu2_le2 := segBound_le_two k₀ k 2 q
  have hu3_le2 := segBound_le_two k₀ k 3 q
  have hformula : totalTangentBound k₀ k q =
      (segBound k₀ k 0 q : ℤ) + (segBound k₀ k 1 q : ℤ) + (segBound k₀ k 2 q : ℤ) +
        (segBound k₀ k 3 q : ℤ) -
        ((junctionCorr k₀ k 0 q : ℤ) + (junctionCorr k₀ k 1 q : ℤ) +
          (junctionCorr k₀ k 2 q : ℤ)) := by
    rw [totalTangentBound_def, Fin.sum_univ_four, Fin.sum_univ_three]
  have hlt3_done : totalTangentBound k₀ k q ≤ 2 →
      totalTangentBound k₀ k q ≤ 3 ∧ (totalTangentBound k₀ k q = 3 → 0 ≤ q 0 ∧ q 0 ≤ x₄) :=
    fun h2 ↦ ⟨by omega, fun h3 ↦ by omega⟩
  have hin_done : 0 ≤ q 0 → q 0 ≤ x₄ → totalTangentBound k₀ k q ≤ 3 →
      totalTangentBound k₀ k q ≤ 3 ∧ (totalTangentBound k₀ k q = 3 → 0 ≤ q 0 ∧ q 0 ≤ x₄) :=
    fun hlo hhi h3 ↦ ⟨h3, fun _ ↦ ⟨hlo, hhi⟩⟩
  rcases lt_trichotomy (q 1) y₁ with hy_lt_y1 | hy_eq_y1 | hy_gt_y1
  · -- Band 1: `q 1 < y₁`
    have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).2.2]
    have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h2).2.2.1]
    have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.2.1]
    have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.1]
    have hmid : (segBound k₀ k 1 q : ℤ) + (segBound k₀ k 2 q : ℤ) -
        (junctionCorr k₀ k 1 q : ℤ) ≤ 1 := by
      rcases lt_trichotomy (q 0) x₂ with hx_lt | hx_eq | hx_gt
      · have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk hx_lt (hy_lt_y1.trans hy12).le
        omega
      · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq
        omega
      · have hu1_0 := segBound_one_eq_zero_of_gt_x2_lt_y1 hx_gt hy_lt_y1
        omega
    rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
    · have hu0_0 := segBound_zero_eq_zero_of_neg_x_lt_y1 hx_neg hy_lt_y1
      exact hlt3_done (by omega)
    · rcases le_or_gt (q 0) x₄ with hx_le_x4 | hx_gt_x4
      · exact hin_done hx_nn hx_le_x4 (by omega)
      · have hu3_0 := segBound_three_eq_zero_of_gt_x4_le_y4 hk hx_gt_x4
          (hy_lt_y1.trans (hy12.trans hy24)).le
        exact hlt3_done (by omega)
  · -- Band 2: `q 1 = y₁` (`δ_0 = 1`)
    have hj0 := junctionCorr_eq_one_of_zero (k₀ := k₀) hk hy_eq_y1
    have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.2.1]
    have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
      segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.1]
    have hu01_le3 : segBound k₀ k 0 q + segBound k₀ k 1 q ≤ 3 := by
      by_cases hu0_2 : segBound k₀ k 0 q = 2
      · have h0 := segBound_zero_eq_two_imp hk₀ hk hu0_2
        have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
          segBound_ne_two_le_one fun h1 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h1).1]
        omega
      · have := segBound_ne_two_le_one hu0_2; omega
    rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
    · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).1]
      have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h2).1]
      have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk
        (hx_neg.trans (hx1_pos.trans (hx13.trans hx32))) (hy_eq_y1.trans_lt hy12).le
      exact hlt3_done (by omega)
    · rcases le_or_gt (q 0) x₄ with hx_le_x4 | hx_gt_x4
      · have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk
          (hx_le_x4.trans_lt (hx43.trans hx32)) (hy_eq_y1.trans_lt hy12).le
        exact hin_done hx_nn hx_le_x4 (by omega)
      · have hu3_0 := segBound_three_eq_zero_of_gt_x4_le_y4 hk hx_gt_x4
          (hy_eq_y1.trans_lt (hy12.trans hy24)).le
        rcases lt_trichotomy (q 0) x₂ with hx_lt_x2 | hx_eq_x2 | hx_gt_x2
        · have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk hx_lt_x2
            (hy_eq_y1.trans_lt hy12).le
          exact hlt3_done (by omega)
        · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq_x2
          exact hlt3_done (by omega)
        · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by
              linarith [(segBound_zero_eq_two_imp hk₀ hk h2).2.1, hx13, hx32]
          have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h2).2.1]
          exact hlt3_done (by omega)
  · -- Remaining bands: `y₁ < q 1`
    rcases le_or_gt (q 1) y₂ with hy_le_y2 | hy_gt_y2
    · -- Band 3: `y₁ < q 1 ≤ y₂`
      have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.1]
      have hu01_le2 : segBound k₀ k 0 q + segBound k₀ k 1 q ≤ 2 := by
        rcases le_or_gt (q 0) x₁ with hx_le_x1 | hx_gt_x1
        · have hu1_0 := segBound_one_eq_zero_of_le_x1_gt_y1 hk₀ hk hx_le_x1 hy_gt_y1
          omega
        · have hu0_0 := segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk hx_gt_x1.le hy_gt_y1
          omega
      rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
      · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).1]
        have hu1_0 := segBound_one_eq_zero_of_le_x1_gt_y1 hk₀ hk (hx_neg.trans hx1_pos).le hy_gt_y1
        have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk
          (hx_neg.trans (hx1_pos.trans (hx13.trans hx32))) hy_le_y2
        exact hlt3_done (by omega)
      · rcases le_or_gt (q 0) x₄ with hx_le_x4 | hx_gt_x4
        · have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk
            (hx_le_x4.trans_lt (hx43.trans hx32)) hy_le_y2
          exact hin_done hx_nn hx_le_x4 (by omega)
        · have hu3_0 := segBound_three_eq_zero_of_gt_x4_le_y4 hk hx_gt_x4 (hy_le_y2.trans hy24.le)
          rcases lt_trichotomy (q 0) x₂ with hx_lt_x2 | hx_eq_x2 | hx_gt_x2
          · have hu2_0 := segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk hx_lt_x2 hy_le_y2
            exact hlt3_done (by omega)
          · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq_x2
            have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
              segBound_ne_two_le_one fun h2 ↦ by
                linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.2.1]
            exact hlt3_done (by omega)
          · have hu0_0 := segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk
              (hx13.trans (hx32.trans hx_gt_x2)).le hy_gt_y1
            have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
              segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h2).2.1]
            have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
              segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.1]
            exact hlt3_done (by omega)
    · -- Remaining bands: `y₂ < q 1`
      have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_one_eq_two_imp hk₀ hk h2).2.2.2]
      rcases lt_trichotomy (q 1) y₃ with hy_lt_y3 | hy_eq_y3 | hy_gt_y3
      · -- Band 4: `y₂ < q 1 < y₃`
        rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
        · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).1]
          have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk
            (hx_neg.trans (hx1_pos.trans (hx13.trans hx32))) hy_gt_y2.le
          have hu2_0 := segBound_two_eq_zero_of_le_x3_lt_y3 hk
            (hx_neg.trans (hx4_pos.trans hx43)).le hy_lt_y3
          have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).1]
          exact hlt3_done (by omega)
        · rcases le_or_gt (q 0) x₄ with hx_le_x4 | hx_gt_x4
          · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk
              (hx_le_x4.trans_lt (hx43.trans hx32)) hy_gt_y2.le
            have hu2_0 := segBound_two_eq_zero_of_le_x3_lt_y3 hk
              (hx_le_x4.trans hx43.le) hy_lt_y3
            have hu03_le3 : segBound k₀ k 0 q + segBound k₀ k 3 q ≤ 3 := by
              by_cases hu3_2 : segBound k₀ k 3 q = 2
              · obtain ⟨hx4_le, _, hy4_lt, _⟩ := segBound_three_eq_two_imp hk₀ hk hu3_2
                have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx4_le hy4_lt
                omega
              · have := segBound_ne_two_le_one hu3_2; omega
            exact hin_done hx_nn hx_le_x4 (by omega)
          · rcases le_or_gt (q 0) x₃ with hx_le_x3 | hx_gt_x3
            · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk (hx_le_x3.trans_lt hx32)
                hy_gt_y2.le
              have hu2_0 := segBound_two_eq_zero_of_le_x3_lt_y3 hk hx_le_x3 hy_lt_y3
              rcases le_or_gt (q 1) y₄ with hy_le_y4 | hy_gt_y4
              · have hu3_0 := segBound_three_eq_zero_of_gt_x4_le_y4 hk hx_gt_x4 hy_le_y4
                exact hlt3_done (by omega)
              · have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx_gt_x4.le hy_gt_y4
                exact hlt3_done (by omega)
            · have hu0_0 := segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk (hx13.trans hx_gt_x3).le
                (hy12.trans hy_gt_y2)
              have hu3_0 := segBound_three_eq_zero_of_ge_x3_lt_y3 hk₀ hk hx_gt_x3.le hy_lt_y3
              rcases lt_trichotomy (q 0) x₂ with hx_lt_x2 | hx_eq_x2 | hx_gt_x2
              · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk hx_lt_x2 hy_gt_y2.le
                exact hlt3_done (by omega)
              · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq_x2
                exact hlt3_done (by omega)
              · have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
                  segBound_ne_two_le_one fun h2 ↦ by
                    linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.1]
                exact hlt3_done (by omega)
      · -- Band 5A: `q 1 = y₃` (`δ_2 = 1`)
        have hj2 := junctionCorr_eq_one_of_two (k₀ := k₀) hk hy_eq_y3
        rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
        · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).1]
          have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk
            (hx_neg.trans (hx1_pos.trans (hx13.trans hx32))) hy_gt_y2.le
          have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by
              linarith [(segBound_two_eq_two_imp hk₀ hk h2).1, hx4_pos, hx43]
          have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).1]
          exact hlt3_done (by omega)
        · rcases le_or_gt (q 0) x₄ with hx_le_x4 | hx_gt_x4
          · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk
              (hx_le_x4.trans_lt (hx43.trans hx32)) hy_gt_y2.le
            have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
              segBound_ne_two_le_one fun h2 ↦ by
                linarith [(segBound_two_eq_two_imp hk₀ hk h2).1, hx43]
            have hu03_le3 : segBound k₀ k 0 q + segBound k₀ k 3 q ≤ 3 := by
              by_cases hu3_2 : segBound k₀ k 3 q = 2
              · obtain ⟨hx4_le, _, hy4_lt, _⟩ := segBound_three_eq_two_imp hk₀ hk hu3_2
                have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx4_le hy4_lt
                omega
              · have := segBound_ne_two_le_one hu3_2; omega
            exact hin_done hx_nn hx_le_x4 (by omega)
          · have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx_gt_x4.le
              (hy_eq_y3.symm ▸ hy43)
            rcases le_or_gt (q 0) x₃ with hx_le_x3 | hx_gt_x3
            · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk (hx_le_x3.trans_lt hx32)
                hy_gt_y2.le
              have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
                segBound_ne_two_le_one fun h2 ↦ by
                  linarith [(segBound_two_eq_two_imp hk₀ hk h2).1]
              exact hlt3_done (by omega)
            · have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
                segBound_ne_two_le_one fun h2 ↦ by
                  linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.1]
              rcases lt_trichotomy (q 0) x₂ with hx_lt_x2 | hx_eq_x2 | hx_gt_x2
              · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk hx_lt_x2 hy_gt_y2.le
                exact hlt3_done (by omega)
              · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq_x2
                exact hlt3_done (by omega)
              · have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
                  segBound_ne_two_le_one fun h2 ↦ by
                    linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.1]
                exact hlt3_done (by omega)
      · -- Band 5B: `y₃ < q 1`
        have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.2.2]
        have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.2]
        have hmid : (segBound k₀ k 1 q : ℤ) + (segBound k₀ k 2 q : ℤ) -
            (junctionCorr k₀ k 1 q : ℤ) ≤ 1 := by
          rcases lt_trichotomy (q 0) x₂ with hx_lt | hx_eq | hx_gt
          · have hu1_0 := segBound_one_eq_zero_of_lt_x2_ge_y2 hk hx_lt hy_gt_y2.le
            omega
          · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk hx_eq
            omega
          · have hu2_0 := segBound_two_eq_zero_of_gt_x2_gt_y3 hx_gt hy_gt_y3
            omega
        rcases lt_or_ge (q 0) 0 with hx_neg | hx_nn
        · have hu0_le1 : segBound k₀ k 0 q ≤ 1 :=
            segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_zero_eq_two_imp hk₀ hk h2).1]
          have hu3_0 := segBound_three_eq_zero_of_lt_x4_gt_y3 (hx_neg.trans hx4_pos) hy_gt_y3
          exact hlt3_done (by omega)
        · rcases lt_trichotomy (q 0) x₄ with hx_lt_x4 | hx_eq_x4 | hx_gt_x4
          · have hu3_0 := segBound_three_eq_zero_of_lt_x4_gt_y3 hx_lt_x4 hy_gt_y3
            exact hin_done hx_nn hx_lt_x4.le (by omega)
          · have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx_eq_x4.symm.le
              (hy43.trans hy_gt_y3)
            exact hin_done hx_nn hx_eq_x4.le (by omega)
          · have hu0_0 := segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hx_gt_x4.le
              (hy43.trans hy_gt_y3)
            exact hlt3_done (by omega)

/-- Global tangency upper bound (`lem:global-tangency-count`): `\widehat{N}(q) ≤ 3` for every
`q ∈ ℝ²` and every normalized clothoid (`0 ≤ k₀`, `0 < k`), across all Cases A–C and `k₀ = 0`. -/
theorem totalTangentBound_le_three {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) : totalTangentBound k₀ k q ≤ 3 :=
  (totalTangentBound_bound_and_strip hk₀ hk q).1

/-- Three-tangency strip (`lem:global-tangency-count`, `eq:three-tangency-strip`):
`\widehat{N}(q) = 3` occurs only in the closed strip `x(0) ≤ q_x ≤ x(s_{2π})`. -/
theorem mem_strip_of_totalTangentBound_eq_three {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    {q : EuclideanSpace ℝ (Fin 2)} (h3 : totalTangentBound k₀ k q = 3) :
    point 0 0 k₀ k 0 0 ≤ q 0 ∧ q 0 ≤ point 0 0 k₀ k (sTwoPi k₀ k) 0 := by
  obtain ⟨hlo, hhi⟩ := (totalTangentBound_bound_and_strip hk₀ hk q).2 h3
  rw [point_zero, PiLp.zero_apply, point_sTwoPi_zero_eq_evolute hk, ← divParam_four]
  exact ⟨hlo, hhi⟩

/-! ### 4. Evolute Locus Bound (`\widehat{N}(e(s)) ≤ 2`) -/

private lemma segBound_evolute_open_le_one {k₀ k s : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4)
    (hs : s ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :
    segBound k₀ k i (evolute 0 0 k₀ k s) ≤ 1 := by
  obtain ⟨hx_mem, hfx⟩ := bwdGraphFn_evolute hk₀ hk i hs
  refine segBound_ne_two_le_one fun h2 ↦ ?_
  rw [segBound_def] at h2; dsimp only at h2
  split_ifs at h2 with h0 hc2 <;> try exact absurd h2 (by decide)
  rcases hc2 with ⟨_, _, _, hlt⟩ | ⟨hpM, _, _⟩
  · linarith
  · linarith [hx_mem.2]

private lemma evolute_zero_zero_apply_zero (k₀ k : ℝ) : evolute 0 0 k₀ k 0 0 = 0 := by
  rw [evolute_apply_zero, PiLp.zero_apply, intervalIntegral.integral_same, angle_zero,
    curvature_zero, Real.sin_zero]
  ring

private lemma segBound_evolute_div_castSucc_le_one {k₀ k : ℝ} (_hk : 0 < k) {i : Fin 4}
    (hi : 0 < k₀ ∨ i ≠ 0) :
    segBound k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) ≤ 1 := by
  refine segBound_ne_two_le_one fun h2 ↦ ?_
  rw [segBound_def] at h2; dsimp only at h2
  split_ifs at h2 with h0 hc2 <;> try exact absurd h2 (by decide)
  have hp0 : (bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc))) 0 =
      bwdMaxX k₀ k i := by
    by_cases hi0 : i = 0
    · subst hi0
      have hk₀_pos : 0 < k₀ := hi.resolve_right (by decide)
      rw [show (0 : Fin 4).castSucc = 0 from rfl, divParam_zero hk₀_pos.le, bwdMaxX_zero,
        bwdFrame_zero, vec2_zero, evolute_zero_zero_apply_zero, sub_zero]
    · rw [bwdMaxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
  have hp1 : (bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc))) 1 =
      bwdMaxY k₀ k i := (bwdMaxY_def k₀ k i).symm
  rcases hc2 with ⟨_, hp_lt, _, _⟩ | ⟨_, _, h00 | hpY⟩
  · linarith
  · exact hi.elim (fun hk₀_pos ↦ hk₀_pos.ne' h00.2) (fun hne ↦ hne h00.1)
  · linarith

private lemma segBound_evolute_div_succ_le_one {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (i : Fin 4) :
    segBound k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.succ)) ≤ 1 := by
  have hM_pos := bwdMaxX_pos hk₀ hk i
  refine segBound_ne_two_le_one fun h2 ↦ ?_
  rw [segBound_def] at h2; dsimp only at h2
  split_ifs at h2 with h0 hc2 <;> try exact absurd h2 (by decide)
  have hp : bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.succ)) = 0 := by
    simp [bwdFrame_def]
  rw [hp, PiLp.zero_apply] at hc2
  rcases hc2 with ⟨hpos, _, _, _⟩ | ⟨hM, _, _⟩
  · exact lt_irrefl 0 hpos
  · linarith

/-- Every point `e(s)` on the evolute (`s ∈ [0, s_{2π}]`, `κ(s) ≠ 0`) satisfies
`\widehat{N}(e(s)) ≤ 2`; consequently no query point on the evolute admits three stationary
points. -/
theorem totalTangentBound_evolute_le_two {k₀ k s : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (hs : s ∈ Set.Icc 0 (sTwoPi k₀ k)) (hκ : curvature k₀ k s ≠ 0) :
    totalTangentBound k₀ k (evolute 0 0 k₀ k s) ≤ 2 := by
  set q := evolute 0 0 k₀ k s
  set x₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 0
  set x₂ := evolute 0 0 k₀ k (divParam k₀ k 2) 0
  set x₃ := evolute 0 0 k₀ k (divParam k₀ k 3) 0
  set x₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 0
  set y₁ := evolute 0 0 k₀ k (divParam k₀ k 1) 1
  set y₂ := evolute 0 0 k₀ k (divParam k₀ k 2) 1
  set y₃ := evolute 0 0 k₀ k (divParam k₀ k 3) 1
  set y₄ := evolute 0 0 k₀ k (divParam k₀ k 4) 1
  have hx13 : x₁ < x₃ := divX_one_lt_three hk
  have hx43 : x₄ < x₃ := divX_four_lt_three hk
  have hx32 : x₃ < x₂ := divX_three_lt_two hk
  have hy12 : y₁ < y₂ := divY_one_lt_two hk
  have hy24 : y₂ < y₄ := divY_two_lt_four hk
  have hy43 : y₄ < y₃ := divY_four_lt_three hk
  have hformula : totalTangentBound k₀ k q =
      (segBound k₀ k 0 q : ℤ) + (segBound k₀ k 1 q : ℤ) + (segBound k₀ k 2 q : ℤ) +
        (segBound k₀ k 3 q : ℤ) -
        ((junctionCorr k₀ k 0 q : ℤ) + (junctionCorr k₀ k 1 q : ℤ) +
          (junctionCorr k₀ k 2 q : ℤ)) := by
    rw [totalTangentBound_def, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [← iUnion_segInterval hk₀ hk, Set.mem_iUnion] at hs
  obtain ⟨i, hsi⟩ := hs
  have hui_le1 : segBound k₀ k i q ≤ 1 := by
    rw [mem_segInterval_iff] at hsi
    rcases eq_or_lt_of_le hsi.1 with hsL | hsL_lt
    · subst hsL
      have hhi' : 0 < k₀ ∨ i ≠ 0 := by
        by_cases hi0 : i = 0
        · subst hi0
          refine Or.inl (lt_of_le_of_ne hk₀ fun hk0_eq ↦ hκ ?_)
          subst hk0_eq
          rw [show (0 : Fin 4).castSucc = 0 from rfl, divParam_zero le_rfl, curvature_zero]
        · exact Or.inr hi0
      exact segBound_evolute_div_castSucc_le_one hk hhi'
    · rcases eq_or_lt_of_le hsi.2 with hsR | hsR_lt
      · subst hsR
        exact segBound_evolute_div_succ_le_one hk₀ hk i
      · exact segBound_evolute_open_le_one hk₀ hk i ⟨hsL_lt, hsR_lt⟩
  fin_cases i
  · -- Segment 0 (`s ∈ [s_0, s_{π/2}]`): `q 0 ≤ x₁` and `y₁ ≤ q 1`
    have hu0_le1 : segBound k₀ k 0 q ≤ 1 := hui_le1
    rw [mem_segInterval_iff] at hsi
    change divParam k₀ k 0 ≤ s ∧ s ≤ divParam k₀ k 1 at hsi
    rcases eq_or_lt_of_le hsi.2 with rfl | hs_lt1
    · -- `q = e(s_{π/2})`
      have hj0 := junctionCorr_eq_one_of_zero (k₀ := k₀) hk (rfl : q 1 = y₁)
      have hu1_le1 : segBound k₀ k 1 q ≤ 1 :=
        segBound_evolute_div_castSucc_le_one hk (Or.inr (by decide))
      have hu2_0 : segBound k₀ k 2 q = 0 :=
        segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk (hx13.trans hx32) hy12.le
      have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.1]
      omega
    · -- `s ∈ [s_0, s_{π/2})`
      have hq_coords : q 0 < x₁ ∧ y₁ < q 1 ∧ (x₄ ≤ q 0 → q 1 < y₄) := by
        rcases eq_or_lt_of_le hsi.1 with rfl | hs_gt0
        · have hk₀_pos : 0 < k₀ := lt_of_le_of_ne hk₀ fun h0 ↦ hκ (by
            subst h0; rw [divParam_zero le_rfl, curvature_zero])
          have hq0 : q 0 = 0 := by
            dsimp only [q]
            rw [divParam_zero hk₀, evolute_zero_zero_apply_zero]
          have hq1_gt : y₁ < q 1 := by
            dsimp only [q, y₁]
            exact (divY_one_lt_two hk).trans (divY_two_lt_zero hk₀_pos hk)
          have hx1_pos : 0 < x₁ := divX_pos hk₀ hk (by decide)
          have hx4_pos : 0 < x₄ := divX_pos hk₀ hk (by decide)
          exact ⟨by linarith, hq1_gt, fun hx4_le ↦ absurd (hq0 ▸ hx4_le) (not_le.mpr hx4_pos)⟩
        · obtain ⟨hpmem, hpf⟩ := bwdGraphFn_evolute hk₀ hk 0 ⟨hs_gt0, hs_lt1⟩
          rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero] at hpmem
          rw [bwdFrame_zero, vec2_zero, vec2_one] at hpf
          have hf0 := isTangencyGraph_bwdGraphFn hk₀ hk 0
          rw [← WithBot.coe_zero] at hf0
          have hfp_pos : 0 < bwdGraphFn k₀ k 0 (x₁ - q 0) :=
            hf0.pos (by rw [openInterval_coe, bwdMaxX_zero]; exact hpmem)
          refine ⟨by linarith [hpmem.1], by linarith, fun hx4_le ↦ ?_⟩
          have hp4_mem : x₁ - x₄ ∈ Set.Ioo 0 (bwdMaxX k₀ k 0) := by
            rw [bwdMaxX_zero]
            exact ⟨by linarith [hpmem.1], by linarith [divX_pos hk₀ hk (i := 4) (by decide)]⟩
          obtain ⟨α, hα, hαx, hαy⟩ := exists_divAngle_Ioo_bwdGraphFn hk₀ hk 0 hp4_mem
          rw [show (0 : Fin 4).castSucc = 0 from rfl, show (0 : Fin 4).succ = 1 from rfl,
            divAngle_zero, divAngle_one] at hα
          rw [bwdFrame_zero, vec2_zero] at hαx
          rw [bwdFrame_zero, vec2_one] at hαy
          have hsep := evolute_four_above_seg0 (k₀ := k₀) hk hα.1 hα.2 (by linarith)
          have hmono : bwdGraphFn k₀ k 0 (x₁ - q 0) ≤ bwdGraphFn k₀ k 0 (x₁ - x₄) := by
            rcases eq_or_lt_of_le hx4_le with hxeq | hxlt
            · rw [← hxeq]
            · exact (hf0.strictMonoOn
                (by rw [openInterval_coe, bwdMaxX_zero]; exact hpmem)
                (by rw [openInterval_coe]; exact hp4_mem) (by linarith)).le
          linarith
      obtain ⟨hq0_lt_x1, hq1_gt_y1, hq_below_y4⟩ := hq_coords
      have hu1_0 := segBound_one_eq_zero_of_le_x1_gt_y1 hk₀ hk hq0_lt_x1.le hq1_gt_y1
      rcases lt_trichotomy (q 1) y₃ with hy_lt | hy_eq | hy_gt
      · have hu2_0 := segBound_two_eq_zero_of_le_x3_lt_y3 hk (hq0_lt_x1.trans hx13).le hy_lt
        have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by
            obtain ⟨hx4_le, _, hy4_lt, _⟩ := segBound_three_eq_two_imp hk₀ hk h2
            linarith [hq_below_y4 hx4_le]
        omega
      · have hj2 := junctionCorr_eq_one_of_two (k₀ := k₀) hk hy_eq
        have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by
            linarith [(segBound_two_eq_two_imp hk₀ hk h2).1, hq0_lt_x1, hx13]
        have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by
            obtain ⟨hx4_le, _, _, _⟩ := segBound_three_eq_two_imp hk₀ hk h2
            linarith [hq_below_y4 hx4_le, hy43]
        omega
      · have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_two_eq_two_imp hk₀ hk h2).2.2.2]
        have hq0_lt_x4 : q 0 < x₄ := by
          by_contra! hx4_le
          linarith [hq_below_y4 hx4_le, hy43]
        have hu3_0 := segBound_three_eq_zero_of_lt_x4_gt_y3 hq0_lt_x4 hy_gt
        omega
  · -- Segment 1 (`s ∈ [s_{π/2}, s_π]`)
    have hu1_le1 : segBound k₀ k 1 q ≤ 1 := hui_le1
    rw [mem_segInterval_iff] at hsi
    change divParam k₀ k 1 ≤ s ∧ s ≤ divParam k₀ k 2 at hsi
    rcases eq_or_lt_of_le hsi.1 with rfl | hs_gt1
    · have hj0 := junctionCorr_eq_one_of_zero (k₀ := k₀) hk (rfl : q 1 = y₁)
      have hu0_le1 : segBound k₀ k 0 q ≤ 1 := segBound_evolute_div_succ_le_one hk₀ hk 0
      have hu2_0 : segBound k₀ k 2 q = 0 :=
        segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk (hx13.trans hx32) hy12.le
      have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
        segBound_ne_two_le_one fun h2 ↦ by linarith [(segBound_three_eq_two_imp hk₀ hk h2).2.2.1]
      omega
    · rcases eq_or_lt_of_le hsi.2 with rfl | hs_lt2
      · -- `q = e(s_π)`
        have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk (rfl : q 0 = x₂)
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk (hx13.trans hx32).le hy12
        have hu2_le1 : segBound k₀ k 2 q ≤ 1 :=
          segBound_evolute_div_castSucc_le_one hk (Or.inr (by decide))
        have hu3_0 : segBound k₀ k 3 q = 0 :=
          segBound_three_eq_zero_of_gt_x4_le_y4 hk (hx43.trans hx32) hy24.le
        omega
      · obtain ⟨hpmem, hpf⟩ := bwdGraphFn_evolute hk₀ hk 1 ⟨hs_gt1, hs_lt2⟩
        have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 1) (Or.inr (by decide)) hpmem
        have hf1 := isTangencyGraph_bwdGraphFn hk₀ hk 1
        rw [← WithBot.coe_zero] at hf1
        have hfp_pos : 0 < bwdGraphFn k₀ k 1 ((bwdFrame k₀ k 1 q) 0) :=
          hf1.pos (by rwa [openInterval_coe])
        rw [bwdMaxX_one] at hpmem
        rw [bwdMaxY_one] at hfY
        change bwdGraphFn k₀ k 1 (bwdFrame k₀ k 1 q 0) = bwdFrame k₀ k 1 q 1 at hpf
        rw [hpf] at hfY hfp_pos
        rw [bwdFrame_one, vec2_zero] at hpmem
        rw [bwdFrame_one, vec2_one] at hfY hfp_pos
        change y₂ - q 1 ∈ Set.Ioo 0 (y₂ - y₁) at hpmem
        change x₂ - q 0 < x₂ - x₁ at hfY
        change 0 < x₂ - q 0 at hfp_pos
        have hq0_gt : x₁ < q 0 := by linarith
        have hq0_lt : q 0 < x₂ := by linarith
        have hq1_gt : y₁ < q 1 := by linarith [hpmem.2]
        have hq1_lt : q 1 < y₂ := by linarith [hpmem.1]
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk hq0_gt.le hq1_gt
        have hu2_0 : segBound k₀ k 2 q = 0 :=
          segBound_two_eq_zero_of_lt_x2_le_y2 hk₀ hk hq0_lt hq1_lt.le
        have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
          segBound_ne_two_le_one fun h2 ↦ by
            have h3 := (segBound_three_eq_two_imp hk₀ hk h2).2.2.1
            change y₄ < q 1 at h3
            linarith
        omega
  · -- Segment 2 (`s ∈ [s_π, s_{3π/2}]`)
    have hu2_le1 : segBound k₀ k 2 q ≤ 1 := hui_le1
    rw [mem_segInterval_iff] at hsi
    change divParam k₀ k 2 ≤ s ∧ s ≤ divParam k₀ k 3 at hsi
    rcases eq_or_lt_of_le hsi.1 with rfl | hs_gt2
    · have hj1 := junctionCorr_eq_one_of_one (k₀ := k₀) hk (rfl : q 0 = x₂)
      have hu0_0 : segBound k₀ k 0 q = 0 :=
        segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk (hx13.trans hx32).le hy12
      have hu1_le1 : segBound k₀ k 1 q ≤ 1 := segBound_evolute_div_succ_le_one hk₀ hk 1
      have hu3_0 : segBound k₀ k 3 q = 0 :=
        segBound_three_eq_zero_of_gt_x4_le_y4 hk (hx43.trans hx32) hy24.le
      omega
    · rcases eq_or_lt_of_le hsi.2 with rfl | hs_lt3
      · -- `q = e(s_{3π/2})`
        have hj2 := junctionCorr_eq_one_of_two (k₀ := k₀) hk (rfl : q 1 = y₃)
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk hx13.le (hy12.trans (hy24.trans hy43))
        have hu1_0 : segBound k₀ k 1 q = 0 :=
          segBound_one_eq_zero_of_lt_x2_ge_y2 hk hx32 (hy24.trans hy43).le
        have hu3_le1 : segBound k₀ k 3 q ≤ 1 :=
          segBound_evolute_div_castSucc_le_one hk (Or.inr (by decide))
        omega
      · obtain ⟨hpmem, hpf⟩ := bwdGraphFn_evolute hk₀ hk 2 ⟨hs_gt2, hs_lt3⟩
        have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 2) (Or.inr (by decide)) hpmem
        have hf2 := isTangencyGraph_bwdGraphFn hk₀ hk 2
        rw [← WithBot.coe_zero] at hf2
        have hfp_pos : 0 < bwdGraphFn k₀ k 2 ((bwdFrame k₀ k 2 q) 0) :=
          hf2.pos (by rwa [openInterval_coe])
        rw [bwdMaxX_two] at hpmem
        rw [bwdMaxY_two] at hfY
        change bwdGraphFn k₀ k 2 (bwdFrame k₀ k 2 q 0) = bwdFrame k₀ k 2 q 1 at hpf
        rw [hpf] at hfY hfp_pos
        rw [bwdFrame_two, vec2_zero] at hpmem
        rw [bwdFrame_two, vec2_one] at hfY hfp_pos
        change q 0 - x₃ ∈ Set.Ioo 0 (x₂ - x₃) at hpmem
        change y₃ - q 1 < y₃ - y₂ at hfY
        change 0 < y₃ - q 1 at hfp_pos
        have hq0_gt : x₃ < q 0 := by linarith [hpmem.1]
        have hq0_lt : q 0 < x₂ := by linarith [hpmem.2]
        have hq1_gt : y₂ < q 1 := by linarith
        have hq1_lt : q 1 < y₃ := by linarith
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk (hx13.trans hq0_gt).le
            (hy12.trans hq1_gt)
        have hu1_0 : segBound k₀ k 1 q = 0 :=
          segBound_one_eq_zero_of_lt_x2_ge_y2 hk hq0_lt hq1_gt.le
        have hu3_0 : segBound k₀ k 3 q = 0 :=
          segBound_three_eq_zero_of_ge_x3_lt_y3 hk₀ hk hq0_gt.le hq1_lt
        omega
  · -- Segment 3 (`s ∈ [s_{3π/2}, s_{2π}]`)
    have hu3_le1 : segBound k₀ k 3 q ≤ 1 := hui_le1
    rw [mem_segInterval_iff] at hsi
    change divParam k₀ k 3 ≤ s ∧ s ≤ divParam k₀ k 4 at hsi
    rcases eq_or_lt_of_le hsi.1 with rfl | hs_gt3
    · have hj2 := junctionCorr_eq_one_of_two (k₀ := k₀) hk (rfl : q 1 = y₃)
      have hu0_0 : segBound k₀ k 0 q = 0 :=
        segBound_zero_eq_zero_of_ge_x1_gt_y1 hk₀ hk hx13.le (hy12.trans (hy24.trans hy43))
      have hu1_0 : segBound k₀ k 1 q = 0 :=
        segBound_one_eq_zero_of_lt_x2_ge_y2 hk hx32 (hy24.trans hy43).le
      have hu2_le1 : segBound k₀ k 2 q ≤ 1 := segBound_evolute_div_succ_le_one hk₀ hk 2
      omega
    · rcases eq_or_lt_of_le hsi.2 with rfl | hs_lt4
      · -- `q = e(s_{2π})`
        have hu1_0 : segBound k₀ k 1 q = 0 :=
          segBound_one_eq_zero_of_lt_x2_ge_y2 hk (hx43.trans hx32) hy24.le
        have hu2_0 : segBound k₀ k 2 q = 0 :=
          segBound_two_eq_zero_of_le_x3_lt_y3 hk hx43.le hy43
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x4_ge_y4 hk₀ hk (show x₄ ≤ q 0 from le_rfl)
            (show y₄ ≤ q 1 from le_rfl)
        omega
      · obtain ⟨hpmem, hpf⟩ := bwdGraphFn_evolute hk₀ hk 3 ⟨hs_gt3, hs_lt4⟩
        have hfY := bwdGraphFn_lt_bwdMaxY hk₀ hk (i := 3) (Or.inr (by decide)) hpmem
        have hf3 := isTangencyGraph_bwdGraphFn hk₀ hk 3
        rw [← WithBot.coe_zero] at hf3
        have hfp_pos : 0 < bwdGraphFn k₀ k 3 ((bwdFrame k₀ k 3 q) 0) :=
          hf3.pos (by rwa [openInterval_coe])
        rw [bwdMaxX_three] at hpmem
        rw [bwdMaxY_three] at hfY
        change bwdGraphFn k₀ k 3 (bwdFrame k₀ k 3 q 0) = bwdFrame k₀ k 3 q 1 at hpf
        rw [hpf] at hfY hfp_pos
        rw [bwdFrame_three, vec2_zero] at hpmem
        rw [bwdFrame_three, vec2_one] at hfY hfp_pos
        change q 1 - y₄ ∈ Set.Ioo 0 (y₃ - y₄) at hpmem
        change q 0 - x₄ < x₃ - x₄ at hfY
        change 0 < q 0 - x₄ at hfp_pos
        have hq0_gt : x₄ < q 0 := by linarith
        have hq0_lt : q 0 < x₃ := by linarith
        have hq1_gt : y₄ < q 1 := by linarith [hpmem.1]
        have hq1_lt : q 1 < y₃ := by linarith [hpmem.2]
        have hu0_0 : segBound k₀ k 0 q = 0 :=
          segBound_zero_eq_zero_of_ge_x4_gt_y4 hk₀ hk hq0_gt.le hq1_gt
        have hu1_0 : segBound k₀ k 1 q = 0 :=
          segBound_one_eq_zero_of_lt_x2_ge_y2 hk (hq0_lt.trans hx32) (hy24.trans hq1_gt).le
        have hu2_0 : segBound k₀ k 2 q = 0 :=
          segBound_two_eq_zero_of_le_x3_lt_y3 hk hq0_lt.le hq1_lt
        omega

end Papers.arxiv_2609_10179
