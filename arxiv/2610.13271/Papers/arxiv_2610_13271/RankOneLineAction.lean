module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.MaxPhaseSupport
public import Papers.arxiv_2610_13271.MolnarTheorem
public import Papers.arxiv_2610_13271.RankOneFormula

/-!
# Hilbert-Schmidt Distance and Rank-One Line Rigidity Preliminaries

This module establishes the Hilbert-Schmidt metric `hsDist` on rank-one partial isometries
`Umin H`, characterizes the action of a surjective max-phase isometry on each complex rank-one
line via `lem:scalar`, shows that the complex conjugation orientation `σ` is constant across
`Umin H`, and establishes the trace/Hilbert-Schmidt distance dichotomy needed for topological
sign lifting in `RankOneRigidity`.

## Main declarations

* `hsDist`, `hsDist_sq_eq`, `hsDist_rankOne_le`, `abs_re_rankOneZ_sub_le_hsDist`:
  Hilbert-Schmidt metric on finite-rank operators and its exact formula `2 - 2 * Re Tr(e* v)`
  on `Umin H`.
* `toSchatten`: embedding of finite-rank operators into `SchattenClass p H`.
* `conjBool`: boolean switch between complex identity and complex conjugation.
* `sigma_const_of_isMaxPhaseIsometry`, `rankOne_profile_eq_of_isMaxPhaseIsometry`,
  `hsDist_fU_pair_dichotomy`: global orientation invariance and trace/distance sign dichotomy
  for surjective max-phase isometries on `Umin H`.

## Source correspondence

* Proposition (`prop:rankone-rigidity`), Steps 1–2 (`eq:line-orientation`,
  `eq:absolute-transition`, `eq:orientation-identity`): `sigma_const_of_isMaxPhaseIsometry`,
  `rankOne_profile_eq_of_isMaxPhaseIsometry`, `hsDist_fU_pair_dichotomy`.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Hilbert-Schmidt Distance on Rank-One Partial Isometries -/

section HilbertSchmidtMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Hilbert–Schmidt distance `‖e - v‖₂` between bounded operators on `H`. -/
def hsDist (e v : H →L[ℂ] H) : ℝ :=
  (∑' n : ℕ, ((e - v).singularValue n : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem hsDist_def (e v : H →L[ℂ] H) :
    hsDist e v = (∑' n : ℕ, ((e - v).singularValue n : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [hsDist]

theorem hsDist_nonneg (e v : H →L[ℂ] H) : 0 ≤ hsDist e v := by
  rw [hsDist_def]
  exact Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) 2) _

@[simp] theorem hsDist_self (e : H →L[ℂ] H) : hsDist e e = 0 := by
  rw [hsDist_def, sub_self]; simp

theorem hsDist_symm (e v : H →L[ℂ] H) : hsDist e v = hsDist v e := by
  rw [hsDist_def, hsDist_def]; congr 1; refine tsum_congr fun n ↦ ?_
  have hsub : e - v = (-1 : ℂ) • (v - e) := by ext x; simp
  rw [hsub, ContinuousLinearMap.singularValue_smul]; simp

theorem hsDist_neg_left (e v : H →L[ℂ] H) : hsDist (-e) v = hsDist e (-v) := by
  rw [hsDist_def, hsDist_def]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [show -e - v = (-1 : ℂ) • (e - (-v)) by ext x; simp [sub_eq_add_neg],
    ContinuousLinearMap.singularValue_smul]
  simp

theorem hsDist_neg_neg (e v : H →L[ℂ] H) : hsDist (-e) (-v) = hsDist e v := by
  rw [hsDist_neg_left, neg_neg]

theorem hsDist_eq_schattenQuasiNorm_ofMemSchatten {e v : H →L[ℂ] H}
    (hev : (e - v).MemSchatten 2) :
    hsDist e v = schattenQuasiNorm (ofMemSchatten hev) := by
  rw [hsDist_def, schattenQuasiNorm_of_pos two_pos, op_ofMemSchatten]

theorem hsDist_eq_schattenQuasiNorm {e v : H →L[ℂ] H}
    (hfin : ((e - v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange) :
    hsDist e v = schattenQuasiNorm (ofHasFiniteRange two_pos hfin) := by
  rw [hsDist_def, schattenQuasiNorm_of_pos two_pos, op_ofHasFiniteRange]

theorem rankOne_hasFiniteRange (ξ η : H) :
    ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hle : LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ ℂ ∙ ξ :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have : FiniteDimensional ℂ (ℂ ∙ ξ) := FiniteDimensional.span_of_finite ℂ (by simp)
  have : FiniteDimensional ℂ (LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.iff_fg.mp inferInstance

theorem hasFiniteRange_sub_of {e v : H →L[ℂ] H}
    (he : (e : H →ₗ[ℂ] H).HasFiniteRange) (hv : (v : H →ₗ[ℂ] H).HasFiniteRange) :
    ((e - v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [show ((e - v : H →L[ℂ] H) : H →ₗ[ℂ] H) = (e : H →ₗ[ℂ] H) + -(v : H →ₗ[ℂ] H) by
    ext x; simp [sub_eq_add_neg]]
  exact he.add (by simpa [LinearMap.HasFiniteRange, LinearMap.range_neg] using hv)

theorem hasFiniteRange_of_mem_Umin [CompleteSpace H] {e : H →L[ℂ] H} (he : e ∈ Umin H) :
    (e : H →ₗ[ℂ] H).HasFiniteRange := by
  obtain ⟨ξ, η, _, _, rfl⟩ := mem_Umin_iff.mp he; exact rankOne_hasFiniteRange ξ η

theorem neg_mem_Umin [CompleteSpace H] {e : H →L[ℂ] H} (he : e ∈ Umin H) : -e ∈ Umin H := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  rw [show -rankOne ℂ ξ η = rankOne ℂ (-ξ) η by ext x; simp [rankOne_apply]]
  exact mem_Umin_iff.mpr ⟨-ξ, η, by simp [hξ], hη, rfl⟩

theorem hsDist_triangle [CompleteSpace H] {e v w : H →L[ℂ] H}
    (hev : (e - v).MemSchatten 2) (hvw : (v - w).MemSchatten 2) :
    hsDist e w ≤ hsDist e v + hsDist v w := by
  let A : SchattenClass 2 H := ofMemSchatten hev
  let B : SchattenClass 2 H := ofMemSchatten hvw
  have hAB : (A + B).op = e - w := by simp [A, B]
  rw [show hsDist e w = schattenQuasiNorm (A + B) by
      rw [hsDist_def, schattenQuasiNorm_of_pos two_pos, hAB],
    hsDist_eq_schattenQuasiNorm_ofMemSchatten hev, hsDist_eq_schattenQuasiNorm_ofMemSchatten hvw]
  exact schattenQuasiNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) A B

theorem hsDist_triangle_of_hasFiniteRange [CompleteSpace H] {e v w : H →L[ℂ] H}
    (he : (e : H →ₗ[ℂ] H).HasFiniteRange) (hv : (v : H →ₗ[ℂ] H).HasFiniteRange)
    (hw : (w : H →ₗ[ℂ] H).HasFiniteRange) : hsDist e w ≤ hsDist e v + hsDist v w :=
  hsDist_triangle
    ((ofHasFiniteRange two_pos (hasFiniteRange_sub_of he hv)).memSchatten_of_pos two_pos)
    ((ofHasFiniteRange two_pos (hasFiniteRange_sub_of hv hw)).memSchatten_of_pos two_pos)

theorem hsDist_eq_zero_iff {e v : H →L[ℂ] H} (hev : (e - v).MemSchatten 2) :
    hsDist e v = 0 ↔ e = v := by
  rw [hsDist_eq_schattenQuasiNorm_ofMemSchatten hev, schattenQuasiNorm_eq_zero_iff,
    ← SchattenClass.op_inj, op_ofMemSchatten, SchattenClass.op_zero, sub_eq_zero]

theorem hsDist_rankOne_le [CompleteSpace H] {ξ η ζ θ : H} (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) :
    hsDist (rankOne ℂ ξ η) (rankOne ℂ ζ θ) ≤ ‖ξ - ζ‖ + ‖η - θ‖ := by
  let A : SchattenClass 2 H := mkRankOne two_pos (ξ - ζ) η
  let B : SchattenClass 2 H := mkRankOne two_pos ζ (η - θ)
  have hAB : (A + B).op = rankOne ℂ ξ η - rankOne ℂ ζ θ := by ext x; simp [A, B, rankOne_apply]
  calc hsDist (rankOne ℂ ξ η) (rankOne ℂ ζ θ)
      = schattenQuasiNorm (A + B) := by rw [hsDist_def, schattenQuasiNorm_of_pos two_pos, hAB]
    _ ≤ schattenQuasiNorm A + schattenQuasiNorm B :=
        schattenQuasiNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) A B
    _ = ‖ξ - ζ‖ + ‖η - θ‖ := by
        simp [A, B, schattenQuasiNorm_mkRankOne two_pos, hη, hζ]

theorem hsDist_sq_eq [CompleteSpace H] {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H) :
    hsDist e v ^ 2 = 2 - 2 * (rankOneZ e v).re := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  obtain ⟨ζ, θ, hζ, hθ, rfl⟩ := mem_Umin_iff.mp hv
  have hnn : 0 ≤ ∑' n : ℕ, ((rankOne ℂ ξ η - rankOne ℂ ζ θ).singularValue n : ℝ) ^ (2 : ℝ) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) 2
  rw [hsDist_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
    show rankOne ℂ ξ η - rankOne ℂ ζ θ = (1 : ℂ) • rankOne ℂ ξ η - rankOne ℂ ζ θ from by
      rw [one_smul],
    tsum_singularValue_rankOne_sub_rpow hξ hη hζ hθ two_pos norm_one,
    rankOneProfilePhi_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  simp only [one_mul, Complex.star_def, Complex.conj_re]; ring

theorem hsDist_neg_self [CompleteSpace H] {e : H →L[ℂ] H} (he : e ∈ Umin H) :
    hsDist e (-e) = 2 := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  have hneg : -rankOne ℂ ξ η = rankOne ℂ (-ξ) η := by ext x; simp [rankOne_apply]
  have hsq : hsDist (rankOne ℂ ξ η) (-rankOne ℂ ξ η) ^ 2 = 2 ^ 2 := by
    rw [hsDist_sq_eq (mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩)
        (hneg ▸ mem_Umin_iff.mpr ⟨-ξ, η, by simp [hξ], hη, rfl⟩), hneg, rankOneZ_rankOne,
      inner_neg_right, inner_self_eq_norm_sq_to_K ξ, inner_self_eq_norm_sq_to_K η, hξ, hη]
    norm_num
  nlinarith [hsDist_nonneg (rankOne ℂ ξ η) (-rankOne ℂ ξ η)]

private lemma rankOneZ_rankOne_left [CompleteSpace H] (ξ η : H) (u : H →L[ℂ] H) :
    rankOneZ (rankOne ℂ ξ η) u = ⟪ξ, u η⟫_ℂ := by
  rw [rankOneZ_def,
    show ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘L u = rankOne ℂ η ((u†) ξ) by
      ext x
      simp [InnerProductSpace.adjoint_rankOne, rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left],
    ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.adjoint_inner_left]

theorem norm_rankOneZ_sub_le_hsDist [CompleteSpace H] {e v w : H →L[ℂ] H}
    (he : e ∈ Umin H) (hv : v ∈ Umin H) (hw : w ∈ Umin H) :
    ‖rankOneZ e v - rankOneZ e w‖ ≤ hsDist v w := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  rw [rankOneZ_rankOne_left ξ η v, rankOneZ_rankOne_left ξ η w, ← inner_sub_right]
  have hfin : ((v - w : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
    hasFiniteRange_sub_of (hasFiniteRange_of_mem_Umin hv) (hasFiniteRange_of_mem_Umin hw)
  let D : SchattenClass 2 H := ofHasFiniteRange two_pos hfin
  calc ‖⟪ξ, v η - w η⟫_ℂ‖
      ≤ ‖ξ‖ * ‖(v - w) η‖ := norm_inner_le_norm ξ _
    _ ≤ 1 * (‖v - w‖ * ‖η‖) := by rw [hξ, one_mul, one_mul]; exact (v - w).le_opNorm η
    _ = ‖D.op‖ := by rw [hη, mul_one, one_mul, op_ofHasFiniteRange]
    _ ≤ schattenQuasiNorm D := opNorm_le_schattenQuasiNorm D
    _ = hsDist v w := (hsDist_eq_schattenQuasiNorm hfin).symm

theorem abs_re_rankOneZ_sub_le_hsDist [CompleteSpace H] {e v w : H →L[ℂ] H}
    (he : e ∈ Umin H) (hv : v ∈ Umin H) (hw : w ∈ Umin H) :
    |(rankOneZ e v - rankOneZ e w).re| ≤ hsDist v w :=
  (Complex.abs_re_le_norm _).trans (norm_rankOneZ_sub_le_hsDist he hv hw)

end HilbertSchmidtMetric

/-! ### Section 2: Rank-One Line Action and Orientation Dichotomy -/

section LineAction

/-- Lift a bounded operator `u : H →L[ℂ] H` into `SchattenClass p H` when it has finite range,
and `0` otherwise. -/
def toSchatten {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp0 : 0 < p) (u : H →L[ℂ] H) : SchattenClass p H := by
  classical exact if h : (u : H →ₗ[ℂ] H).HasFiniteRange then ofHasFiniteRange hp0 h else 0

theorem toSchatten_def {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp0 : 0 < p) (u : H →L[ℂ] H) :
    toSchatten hp0 u =
      @dite _ ((u : H →ₗ[ℂ] H).HasFiniteRange) (Classical.propDecidable _)
        (fun h ↦ ofHasFiniteRange hp0 h) (fun _ ↦ 0) := by
  rw [toSchatten]

@[simp] theorem op_toSchatten {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp0 : 0 < p) {u : H →L[ℂ] H} (hu : (u : H →ₗ[ℂ] H).HasFiniteRange) :
    (toSchatten hp0 u).op = u := by
  classical simp [toSchatten_def, hu]

@[simp] theorem toSchatten_rankOne {p : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hp0 : 0 < p) (ξ η : H) :
    toSchatten hp0 (rankOne ℂ ξ η) = mkRankOne hp0 ξ η :=
  SchattenClass.ext <| by rw [op_toSchatten hp0 (rankOne_hasFiniteRange ξ η), op_mkRankOne]

private lemma hasFiniteRange_smul_of {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) {u : H →L[ℂ] H} (hu : (u : H →ₗ[ℂ] H).HasFiniteRange) :
    ((c • u : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hle : LinearMap.range ((c • u : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (u : H →ₗ[ℂ] H) :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.smul_mem _ c ⟨x, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range (u : H →ₗ[ℂ] H)) := Module.Finite.iff_fg.mpr hu
  have : FiniteDimensional ℂ (LinearMap.range ((c • u : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.iff_fg.mp inferInstance

theorem toSchatten_smul {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp0 : 0 < p) (c : ℂ) {u : H →L[ℂ] H} (hu : (u : H →ₗ[ℂ] H).HasFiniteRange) :
    toSchatten hp0 (c • u) = c • toSchatten hp0 u :=
  SchattenClass.ext <| by
    rw [op_toSchatten hp0 (hasFiniteRange_smul_of c hu), SchattenClass.op_smul,
      op_toSchatten hp0 hu]

theorem fU_mem_Umin {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) {e : H →L[ℂ] H}
    (he : e ∈ Umin H) : (f (toSchatten hp0 e)).op ∈ Umin H := by
  rw [Umin_def, Set.mem_ofPred_eq]
  refine (hf.isPartialIsometry_and_rank_one_iff hp0 hp1 hsurj (toSchatten hp0 e)).mpr ?_
  rw [op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he)]; simpa [Umin_def] using he

/-- Apply either the identity (`true`) or complex conjugation (`false`) to `z : ℂ`. -/
def conjBool (σ : Bool) (z : ℂ) : ℂ := if σ then z else star z

theorem conjBool_def (σ : Bool) (z : ℂ) : conjBool σ z = if σ then z else star z := by
  rw [conjBool]

@[simp] theorem conjBool_true (z : ℂ) : conjBool true z = z := by rw [conjBool_def]; rfl
@[simp] theorem conjBool_false (z : ℂ) : conjBool false z = star z := by rw [conjBool_def]; rfl

theorem conjBool_mul (σ : Bool) (a b : ℂ) :
    conjBool σ (a * b) = conjBool σ a * conjBool σ b := by cases σ <;> simp

@[simp] theorem conjBool_re (σ : Bool) (z : ℂ) : (conjBool σ z).re = z.re := by cases σ <;> simp
@[simp] theorem norm_conjBool (σ : Bool) (z : ℂ) : ‖conjBool σ z‖ = ‖z‖ := by cases σ <;> simp

@[simp] theorem conjBool_eq_zero_iff (σ : Bool) (z : ℂ) :
    conjBool σ z = 0 ↔ z = 0 := by cases σ <;> simp

@[simp] theorem conjBool_conjBool (σ : Bool) (z : ℂ) :
    conjBool σ (conjBool σ z) = z := by cases σ <;> simp

private noncomputable def diagUnit : ℂ := ⟨(√2)⁻¹, (√2)⁻¹⟩

private lemma norm_diagUnit : ‖diagUnit‖ = 1 := by
  have hns : ‖diagUnit‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
    simp only [diagUnit]; field_simp [hsq]; linarith
  nlinarith [norm_nonneg diagUnit]

theorem exists_nonzero_orth_of_rank_ge_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hrank : 2 ≤ Module.rank ℂ H) (u : H) :
    ∃ w : H, w ≠ 0 ∧ ⟪u, w⟫_ℂ = 0 := by
  have horth_ne : (ℂ ∙ u)ᗮ ≠ ⊥ := by
    intro hbot
    have : FiniteDimensional ℂ (ℂ ∙ u) := FiniteDimensional.span_of_finite ℂ (by simp)
    have htop : (ℂ ∙ u) = ⊤ :=
      (ℂ ∙ u).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq.symm.trans
        (Submodule.topologicalClosure_eq_top_iff.mpr hbot)
    have hr1 : Module.rank ℂ H ≤ 1 := by
      rw [← rank_top ℂ H, ← htop, ← Module.finrank_eq_rank]
      exact_mod_cast (finrank_span_finset_le_card {u}).trans (by simp)
    exact absurd (hrank.trans hr1) (by norm_num)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  exact ⟨w, hw_ne, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw_mem⟩

private lemma orthComplement_eq_orthComplement_mkRankOne_iff {p : ℝ} (hp0 : 0 < p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H) {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (B : SchattenClass p H) :
    orthComplement B = orthComplement (mkRankOne hp0 ξ η) ↔
      ∃ z : ℂ, z ≠ 0 ∧ B = z • mkRankOne hp0 ξ η := by
  set e := mkRankOne hp0 ξ η
  constructor
  · intro heq
    have he_ne : e ≠ 0 := by
      rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hξ, hη, mul_one]
      exact one_ne_zero
    have hB_ne : B ≠ 0 := fun hB0 ↦ he_ne ((orthComplement_eq_univ_iff e).mp
      (by rw [← heq, hB0, orthComplement_zero]))
    obtain ⟨x₀, hx₀_ne, hx₀_orth⟩ := exists_nonzero_orth_of_rank_ge_two hrank ξ
    obtain ⟨y₀, hy₀_ne, hy₀_orth⟩ := exists_nonzero_orth_of_rank_ge_two hrank η
    have hB_adj_ker (u : H) (hu : ⟪ξ, u⟫_ℂ = 0) : (B.op†) u = 0 := by
      let C := mkRankOne hp0 u y₀
      have hCe : C ∈ orthComplement e := by
        rw [mem_orthComplement_iff, supportOrthogonal_iff]
        exact ⟨by ext x; simp [e, C, hu], by ext x; simp [e, C, hy₀_orth]⟩
      have hval := DFunLike.congr_fun
        (supportOrthogonal_iff.mp (mem_orthComplement_iff.mp (heq ▸ hCe))).1 y₀
      simp only [C, op_mkRankOne, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
        zero_apply] at hval
      exact (smul_eq_zero.mp hval).resolve_left (inner_self_ne_zero.mpr hy₀_ne)
    have hB_ker (v : H) (hv : ⟪η, v⟫_ℂ = 0) : B.op v = 0 := by
      let C := mkRankOne hp0 x₀ v
      have hCe : C ∈ orthComplement e := by
        rw [mem_orthComplement_iff, supportOrthogonal_iff]
        exact ⟨by ext x; simp [e, C, hx₀_orth], by ext x; simp [e, C, hv]⟩
      have hval := DFunLike.congr_fun
        (supportOrthogonal_iff.mp (mem_orthComplement_iff.mp (heq ▸ hCe))).2 x₀
      simp only [C, op_mkRankOne, ContinuousLinearMap.comp_apply, InnerProductSpace.adjoint_rankOne,
        rankOne_apply, map_smul, zero_apply] at hval
      exact (smul_eq_zero.mp hval).resolve_left (inner_self_ne_zero.mpr hx₀_ne)
    have hBop_eq : B.op = rankOne ℂ (B.op η) η := by
      ext x
      have hker : B.op (x - ⟪η, x⟫_ℂ • η) = 0 := hB_ker _ (by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]; simp)
      rw [map_sub, map_smul, sub_eq_zero] at hker; rw [hker, rankOne_apply]
    have hBadj_eq : B.op† = rankOne ℂ ((B.op†) ξ) ξ := by
      ext x
      have hker : (B.op†) (x - ⟪ξ, x⟫_ℂ • ξ) = 0 := hB_adj_ker _ (by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]; simp)
      rw [map_sub, map_smul, sub_eq_zero] at hker; rw [hker, rankOne_apply]
    have hBop_eq' : B.op = rankOne ℂ ξ ((B.op†) ξ) := by
      have h := congrArg ContinuousLinearMap.adjoint hBadj_eq
      rwa [ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.adjoint_rankOne] at h
    have hBη : B.op η = ⟪(B.op†) ξ, η⟫_ℂ • ξ := by
      simpa [rankOne_apply, inner_self_eq_norm_sq_to_K, hη] using
        DFunLike.congr_fun (hBop_eq.symm.trans hBop_eq') η
    have hB_final : B.op = ⟪(B.op†) ξ, η⟫_ℂ • rankOne ℂ ξ η := by
      conv_lhs => rw [hBop_eq, hBη]
      ext x; simp [rankOne_apply, smul_smul]
    refine ⟨⟪(B.op†) ξ, η⟫_ℂ, ?_, ?_⟩
    · intro hz
      apply hB_ne
      exact SchattenClass.ext (by rw [hB_final, hz, zero_smul, SchattenClass.op_zero])
    · exact SchattenClass.ext (by rw [SchattenClass.op_smul, op_mkRankOne]; exact hB_final)
  · rintro ⟨z, hz, rfl⟩
    ext C; rw [mem_orthComplement_iff, mem_orthComplement_iff]
    exact ⟨fun h ↦ by simpa [inv_smul_smul₀ hz] using h.smul_left z⁻¹, fun h ↦ h.smul_left z⟩

private lemma exists_scalar_action_of_rankOne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H) {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) {e : H →L[ℂ] H}
    (he : e ∈ Umin H) :
    ∃ (σ : Bool) (δ : ℂ → ℝ), (∀ z, δ z = 1 ∨ δ z = -1) ∧ (∀ z, δ (-z) = δ z) ∧ δ 1 = 1 ∧
      ∀ z : ℂ, f (z • toSchatten hp0 e) = (δ z : ℂ) • (conjBool σ z • f (toSchatten hp0 e)) := by
  classical
  let eS := toSchatten hp0 e
  have heS_op : eS.op = e := op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he)
  obtain ⟨ξ, η, hξ, hη, he_eq⟩ := mem_Umin_iff.mp he
  have heS_mk : eS = mkRankOne hp0 ξ η := SchattenClass.ext (by rw [heS_op, he_eq, op_mkRankOne])
  obtain ⟨ξ', η', hξ', hη', hf_eq⟩ := mem_Umin_iff.mp (fU_mem_Umin hp0 hp1 hf hsurj he)
  have hf_mk : f eS = mkRankOne hp0 ξ' η' := SchattenClass.ext (by rw [hf_eq, op_mkRankOne])
  have hf_ne : f eS ≠ 0 := by
    rw [hf_mk, ne_eq, ← schattenQuasiNorm_eq_zero_iff, schattenQuasiNorm_mkRankOne hp0, hξ', hη',
      mul_one]; exact one_ne_zero
  have heS_norm : schattenQuasiNorm eS = 1 := by
    rw [heS_mk, schattenQuasiNorm_mkRankOne hp0, hξ, hη, mul_one]
  have hf_norm : schattenQuasiNorm (f eS) = 1 := by rw [hf.norm_map, heS_norm]
  have hcol (z : ℂ) : ∃ c : ℂ, f (z • eS) = c • f eS := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp [hf.map_zero]⟩
    · have horth : orthComplement (z • eS) = orthComplement eS := by
        rw [heS_mk]; exact (orthComplement_eq_orthComplement_mkRankOne_iff hp0 hrank hξ hη _).mpr
          ⟨z, hz, rfl⟩
      have horth_f : orthComplement (f (z • eS)) = orthComplement (f eS) := subset_antisymm
        ((hf.orthComplement_subset_iff hp0 hp1 hsurj (z • eS) eS).mpr horth.le)
        ((hf.orthComplement_subset_iff hp0 hp1 hsurj eS (z • eS)).mpr horth.symm.le)
      rw [hf_mk] at horth_f
      obtain ⟨c, _, hc⟩ := (orthComplement_eq_orthComplement_mkRankOne_iff hp0 hrank hξ' hη' _).mp
        horth_f
      exact ⟨c, by rwa [hf_mk]⟩
  let φ : ℂ → ℂ := fun z ↦ Classical.choose (hcol z)
  have hφ (z : ℂ) : f (z • eS) = φ z • f eS := Classical.choose_spec (hcol z)
  have hφ_one : φ 1 = 1 := smul_left_injective ℂ hf_ne (by simpa using (hφ 1).symm)
  have hφ_surj : Function.Surjective φ := by
    intro w; rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, (smul_eq_zero.mp (by rw [← hφ 0, zero_smul, hf.map_zero])).resolve_right hf_ne⟩
    · obtain ⟨B, hB⟩ := hsurj (w • f eS)
      have horth_f : orthComplement (f B) = orthComplement (f eS) := by
        rw [hB, hf_mk]
        exact (orthComplement_eq_orthComplement_mkRankOne_iff hp0 hrank hξ' hη' _).mpr ⟨w, hw, rfl⟩
      have horth : orthComplement B = orthComplement eS := subset_antisymm
        ((hf.orthComplement_subset_iff hp0 hp1 hsurj B eS).mp horth_f.le)
        ((hf.orthComplement_subset_iff hp0 hp1 hsurj eS B).mp horth_f.symm.le)
      rw [heS_mk] at horth
      obtain ⟨z, _, rfl⟩ := (orthComplement_eq_orthComplement_mkRankOne_iff hp0 hrank hξ hη B).mp
        horth
      rw [← heS_mk, hφ z] at hB
      exact ⟨z, smul_left_injective ℂ hf_ne hB⟩
  have hφ_max (z w : ℂ) : max ‖φ z + φ w‖ ‖φ z - φ w‖ = max ‖z + w‖ ‖z - w‖ := by
    have h := (isMaxPhaseIsometry_def f).mp hf (z • eS) (w • eS)
    simpa [hφ z, hφ w, maxPhaseKernel_def, ← add_smul, ← sub_smul, schattenQuasiNorm_smul,
      hf_norm, heS_norm] using h
  obtain ⟨δ, hδ_val, hδ_even, hcases⟩ :=
    exists_even_sign_id_or_conj_of_complex_maxPhase hφ_surj hφ_max hφ_one
  have hδ1 : δ 1 = 1 := (hδ_val 1).resolve_right fun h1 ↦ by
    rcases hcases with hid | hconj
    · have := hid 1; rw [hφ_one, h1] at this; norm_num at this
    · have := hconj 1; rw [hφ_one, h1] at this; norm_num at this
  rcases hcases with hid | hconj
  · exact ⟨true, δ, hδ_val, hδ_even, hδ1, fun z ↦ by
      rw [hφ z, hid z, conjBool_true, Complex.real_smul, smul_smul]⟩
  · exact ⟨false, δ, hδ_val, hδ_even, hδ1, fun z ↦ by
      rw [hφ z, hconj z, conjBool_false, Complex.real_smul, Complex.star_def, smul_smul]⟩

private lemma eq_or_eq_neg_of_abs_re_mul_star_eq {w z : ℂ}
    (h : ∀ lam : ℂ, ‖lam‖ = 1 → |(lam * star w).re| = |(lam * star z).re|) :
    w = z ∨ w = -z := by
  have hre : |w.re| = |z.re| := by simpa using h 1 norm_one
  have him : |w.im| = |z.im| := by simpa using h Complex.I Complex.norm_I
  have hsum_abs : |w.re + w.im| = |z.re + z.im| := by
    have hμ_eq := h diagUnit norm_diagUnit
    have hcalc (x : ℂ) : (diagUnit * star x).re = (√2)⁻¹ * (x.re + x.im) := by
      simp [diagUnit, Complex.mul_re]; ring
    rw [hcalc w, hcalc z, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (√2)⁻¹)] at hμ_eq
    exact mul_left_cancel₀ (by positivity : ((√2)⁻¹ : ℝ) ≠ 0) hμ_eq
  have hre_sq : w.re ^ 2 = z.re ^ 2 := by rw [← sq_abs, ← sq_abs z.re, hre]
  have him_sq : w.im ^ 2 = z.im ^ 2 := by rw [← sq_abs, ← sq_abs z.im, him]
  have hsum_sq : (w.re + w.im) ^ 2 = (z.re + z.im) ^ 2 := by
    rw [← sq_abs, ← sq_abs (z.re + z.im), hsum_abs]
  have hprod : w.re * w.im = z.re * z.im := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with h1 | h1 <;> rcases eq_or_ne z.re 0 with hz0 | hz0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h2 | h2
    exacts [Or.inl (Complex.ext h1 h2), Or.inr (Complex.ext (by simp [h1, hz0]) (by simp [h2]))]
  · exact Or.inl (Complex.ext h1 (mul_left_cancel₀ hz0 (h1 ▸ hprod)))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h2 | h2
    exacts [Or.inl (Complex.ext (by simp [h1, hz0]) h2), Or.inr (Complex.ext h1 (by simp [h2]))]
  · exact Or.inr (Complex.ext h1 (mul_left_cancel₀ (neg_ne_zero.mpr hz0)
      (by rw [← h1, hprod, h1]; simp [mul_neg, neg_mul])))

theorem rankOne_profile_eq_of_isMaxPhaseIsometry {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f)
    {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H)
    {σ_e : Bool} {δ_e : ℂ → ℝ} (hδ_e : ∀ z, δ_e z = 1 ∨ δ_e z = -1)
    (hact_e : ∀ z : ℂ, f (z • toSchatten hp0 e) =
      (δ_e z : ℂ) • (conjBool σ_e z • f (toSchatten hp0 e))) :
    let fe := (f (toSchatten hp0 e)).op; let fv := (f (toSchatten hp0 v)).op
    rankOneD fe fv = rankOneD e v ∧ ‖rankOneZ fe fv‖ = ‖rankOneZ e v‖ ∧
      (rankOneZ fe fv = conjBool σ_e (rankOneZ e v) ∨
        rankOneZ fe fv = -conjBool σ_e (rankOneZ e v)) := by
  intro fe fv
  obtain ⟨ξ, η, hξ, hη, he_eq⟩ := mem_Umin_iff.mp he
  obtain ⟨ζ, θ, hζ, hθ, hv_eq⟩ := mem_Umin_iff.mp hv
  obtain ⟨ξ', η', hξ', hη', hfe_eq⟩ := mem_Umin_iff.mp (fU_mem_Umin hp0 hp1 hf hsurj he)
  obtain ⟨ζ', θ', hζ', hθ', hfv_eq⟩ := mem_Umin_iff.mp (fU_mem_Umin hp0 hp1 hf hsurj hv)
  have hmax_rpow (A B : SchattenClass p H) : maxPhaseKernel p A B ^ p =
      max (∑' n : ℕ, ((A + B).op.singularValue n : ℝ) ^ p)
        (∑' n : ℕ, ((A - B).op.singularValue n : ℝ) ^ p) := by
    rw [maxPhaseKernel_def, ← schattenQuasiNorm_rpow hp0 (A + B),
      ← schattenQuasiNorm_rpow hp0 (A - B)]
    rcases le_total (schattenQuasiNorm (A + B)) (schattenQuasiNorm (A - B)) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (schattenQuasiNorm_nonneg _) h hp0.le)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (schattenQuasiNorm_nonneg _) h hp0.le)]
  have hphi_eq (lam : ℂ) (hlam : ‖lam‖ = 1) : rankOneProfilePhi p (rankOneD fe fv)
        (2 + 2 * |(lam * star (conjBool σ_e (rankOneZ fe fv))).re|) =
      rankOneProfilePhi p (rankOneD e v) (2 + 2 * |(lam * star (rankOneZ e v)).re|) := by
    have hmp := congrArg (· ^ p) ((isMaxPhaseIsometry_def f).mp hf (lam • toSchatten hp0 e)
      (toSchatten hp0 v))
    rw [hmax_rpow, hmax_rpow, hact_e lam, smul_smul] at hmp
    set μ : ℂ := (δ_e lam : ℂ) * conjBool σ_e lam
    have hμ : ‖μ‖ = 1 := by rcases hδ_e lam with h1 | h1 <;> simp [μ, h1, norm_conjBool, hlam]
    have hl1 : (μ • f (toSchatten hp0 e) + f (toSchatten hp0 v)).op =
        μ • rankOne ℂ ξ' η' + rankOne ℂ ζ' θ' := by
      rw [SchattenClass.op_add, SchattenClass.op_smul, ← hfe_eq, ← hfv_eq]
    have hl2 : (μ • f (toSchatten hp0 e) - f (toSchatten hp0 v)).op =
        μ • rankOne ℂ ξ' η' - rankOne ℂ ζ' θ' := by
      rw [SchattenClass.op_sub, SchattenClass.op_smul, ← hfe_eq, ← hfv_eq]
    have hr1 : (lam • toSchatten hp0 e + toSchatten hp0 v).op =
        lam • rankOne ℂ ξ η + rankOne ℂ ζ θ := by
      rw [SchattenClass.op_add, SchattenClass.op_smul,
        op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he),
        op_toSchatten hp0 (hasFiniteRange_of_mem_Umin hv), he_eq, hv_eq]
    have hr2 : (lam • toSchatten hp0 e - toSchatten hp0 v).op =
        lam • rankOne ℂ ξ η - rankOne ℂ ζ θ := by
      rw [SchattenClass.op_sub, SchattenClass.op_smul,
        op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he),
        op_toSchatten hp0 (hasFiniteRange_of_mem_Umin hv), he_eq, hv_eq]
    rw [hl1, hl2, hr1, hr2, max_tsum_singularValue_rankOne_rpow hξ' hη' hζ' hθ' hp0 hμ,
      max_tsum_singularValue_rankOne_rpow hξ hη hζ hθ hp0 hlam,
      ← hfe_eq, ← hfv_eq, ← he_eq, ← hv_eq] at hmp
    have hre_eq : |(μ * star (rankOneZ fe fv)).re| =
        |(lam * star (conjBool σ_e (rankOneZ fe fv))).re| := by
      have h1 : |(μ * star (rankOneZ fe fv)).re| =
          |(conjBool σ_e lam * star (rankOneZ fe fv)).re| := by
        rcases hδ_e lam with h1 | h1
        · simp [μ, h1]
        · rw [show μ * star (rankOneZ fe fv) = -(conjBool σ_e lam * star (rankOneZ fe fv)) by
            simp [μ, h1], Complex.neg_re, abs_neg]
      rw [h1]; cases σ_e <;> simp
    rwa [hre_eq] at hmp
  have hD_f : rankOneD fe fv ∈ Set.Icc 0 1 := by
    rw [show fe = rankOne ℂ ξ' η' from hfe_eq, show fv = rankOne ℂ ζ' θ' from hfv_eq]
    exact rankOneD_mem_Icc hξ' hη' hζ' hθ'
  have hD_e : rankOneD e v ∈ Set.Icc 0 1 := he_eq ▸ hv_eq ▸ rankOneD_mem_Icc hξ hη hζ hθ
  have hbd (a b c d : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
      2 * √(rankOneD (rankOne ℂ a b) (rankOne ℂ c d)) ≤
        2 - 2 * ‖rankOneZ (rankOne ℂ a b) (rankOne ℂ c d)‖ := by
    rcases eq_or_ne (rankOneZ (rankOne ℂ a b) (rankOne ℂ c d)) 0 with hz | hz
    · simpa [hz] using two_mul_sqrt_rankOneD_le ha hb hc hd norm_one
    · set z := rankOneZ (rankOne ℂ a b) (rankOne ℂ c d)
      have hlam : ‖z / ‖z‖‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
      have h2 := two_mul_sqrt_rankOneD_le ha hb hc hd hlam
      have hre : |((z / ‖z‖) * star z).re| = ‖z‖ := by
        have hprod : (z / ‖z‖) * star z = ((‖z‖ : ℝ) : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, mul_comm z, Complex.conj_mul']
          have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          field_simp [hn]
        rw [hprod, Complex.ofReal_re, abs_norm]
      rwa [hre] at h2
  have hb_f : 2 * √(rankOneD fe fv) ≤ 2 - 2 * ‖conjBool σ_e (rankOneZ fe fv)‖ := by
    rw [norm_conjBool, show fe = rankOne ℂ ξ' η' from hfe_eq,
      show fv = rankOne ℂ ζ' θ' from hfv_eq]; exact hbd ξ' η' ζ' θ' hξ' hη' hζ' hθ'
  have hb_e : 2 * √(rankOneD e v) ≤ 2 - 2 * ‖rankOneZ e v‖ := by
    rw [he_eq, hv_eq]; exact hbd ξ η ζ θ hξ hη hζ hθ
  obtain ⟨hD_eq, hZ_norm⟩ :=
    eq_and_norm_eq_of_rankOneProfilePhi_eq hp0 (by linarith) hD_f hD_e hb_f hb_e hphi_eq
  have hre_abs_eq (lam : ℂ) (hlam : ‖lam‖ = 1) :
      |(lam * star (conjBool σ_e (rankOneZ fe fv))).re| = |(lam * star (rankOneZ e v)).re| := by
    have hp := hphi_eq lam hlam; rw [hD_eq] at hp
    have h1 : 2 * √(rankOneD e v) ≤ 2 + 2 * |(lam * star (conjBool σ_e (rankOneZ fe fv))).re| := by
      linarith [hb_e, norm_nonneg (rankOneZ e v),
        abs_nonneg ((lam * star (conjBool σ_e (rankOneZ fe fv))).re)]
    have h2 : 2 * √(rankOneD e v) ≤ 2 + 2 * |(lam * star (rankOneZ e v)).re| := by
      linarith [hb_e, norm_nonneg (rankOneZ e v), abs_nonneg ((lam * star (rankOneZ e v)).re)]
    have := (strictMonoOn_rankOneProfilePhi_right hp0 hD_e.1).injOn h1 h2 hp; linarith
  refine ⟨hD_eq, by simpa [norm_conjBool] using hZ_norm, ?_⟩
  rcases eq_or_eq_neg_of_abs_re_mul_star_eq hre_abs_eq with h1 | h1
  · left; have h2 := congrArg (conjBool σ_e) h1; cases σ_e <;> simpa using h2
  · right; have h2 := congrArg (conjBool σ_e) h1; cases σ_e <;> simpa using h2

private lemma exists_unit_nonorth_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ⟪a, u⟫_ℂ ≠ 0 ∧ ⟪u, b⟫_ℂ ≠ 0 := by
  by_cases hab : ⟪a, b⟫_ℂ = 0
  · let u : H := ((√2)⁻¹ : ℂ) • (a + b)
    have hsq : ‖a + b‖ ^ 2 = 2 := by
      have h := norm_add_sq (𝕜 := ℂ) a b; rw [ha, hb, hab, RCLike.zero_re] at h; linarith
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← Real.sqrt_sq (norm_nonneg (a + b)), hsq, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
    have hrt : ((√2)⁻¹ : ℂ) ≠ 0 := by simp [Real.sqrt_ne_zero'.mpr two_pos]
    exact ⟨u, hu,
      by simp [u, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, ha, hab, hrt],
      by simp [u, inner_smul_left, inner_add_left, inner_self_eq_norm_sq_to_K, hb, hab, hrt]⟩
  · exact ⟨a, ha, by rw [inner_self_eq_norm_sq_to_K, ha]; norm_num, hab⟩

theorem sigma_const_of_isMaxPhaseIsometry {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H) {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ σ : Bool, ∀ e ∈ Umin H, ∃ δ : ℂ → ℝ,
      (∀ z, δ z = 1 ∨ δ z = -1) ∧ (∀ z, δ (-z) = δ z) ∧ δ 1 = 1 ∧
        ∀ z : ℂ, f (z • toSchatten hp0 e) = (δ z : ℂ) • (conjBool σ z • f (toSchatten hp0 e)) := by
  classical
  have hact (e : H →L[ℂ] H) (he : e ∈ Umin H) :=
    exists_scalar_action_of_rankOne hp0 hp1 hrank hf hsurj he
  let σ_of : ∀ e : H →L[ℂ] H, e ∈ Umin H → Bool := fun e he ↦ Classical.choose (hact e he)
  let δ_of : ∀ e : H →L[ℂ] H, e ∈ Umin H → (ℂ → ℝ) :=
    fun e he ↦ Classical.choose (Classical.choose_spec (hact e he))
  have hspec (e : H →L[ℂ] H) (he : e ∈ Umin H) :=
    Classical.choose_spec (Classical.choose_spec (hact e he))
  have hσ_nz {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H) (hz : rankOneZ e v ≠ 0) :
      σ_of e he = σ_of v hv := by
    have hμv : diagUnit • v ∈ Umin H := by
      obtain ⟨ζ, θ, hζ, hθ, rfl⟩ := mem_Umin_iff.mp hv
      rw [show diagUnit • rankOne ℂ ζ θ = rankOne ℂ (diagUnit • ζ) θ by
        ext x; simp [rankOne_apply, smul_smul]]
      exact mem_Umin_iff.mpr ⟨diagUnit • ζ, θ, by simp [norm_smul, norm_diagUnit, hζ], hθ, rfl⟩
    have h1 := (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hv
      (hspec e he).1 (hspec e he).2.2.2).2.2
    have h2 := (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hμv
      (hspec e he).1 (hspec e he).2.2.2).2.2
    have hZ_smul : rankOneZ e (diagUnit • v) = diagUnit * rankOneZ e v := by
      rw [rankOneZ_def, rankOneZ_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.operatorTrace_smul]
    have hfu_smul : (f (toSchatten hp0 (diagUnit • v))).op =
        ((δ_of v hv diagUnit : ℂ) * conjBool (σ_of v hv) diagUnit) •
          (f (toSchatten hp0 v)).op := by
      rw [toSchatten_smul hp0 diagUnit (hasFiniteRange_of_mem_Umin hv),
        (hspec v hv).2.2.2 diagUnit, smul_smul, SchattenClass.op_smul]
    have hZ_f : rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 (diagUnit • v))).op =
        ((δ_of v hv diagUnit : ℂ) * conjBool (σ_of v hv) diagUnit) *
          rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op := by
      rw [hfu_smul, rankOneZ_def, rankOneZ_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.operatorTrace_smul]
    rw [hZ_smul, hZ_f, conjBool_mul] at h2
    have him_eq : conjBool (σ_of v hv) diagUnit = conjBool (σ_of e he) diagUnit ∨
        conjBool (σ_of v hv) diagUnit = -conjBool (σ_of e he) diagUnit := by
      have hsq1 : rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op ^ 2 =
          conjBool (σ_of e he) (rankOneZ e v) ^ 2 := by
        rcases h1 with h1 | h1
        · rw [h1]
        · rw [h1]; ring
      have hsq2 : ((δ_of v hv diagUnit : ℂ) * conjBool (σ_of v hv) diagUnit *
            rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op) ^ 2 =
          (conjBool (σ_of e he) diagUnit * conjBool (σ_of e he) (rankOneZ e v)) ^ 2 := by
        rcases h2 with h2 | h2
        · rw [h2]
        · rw [h2]; ring
      have hdsq : (δ_of v hv diagUnit : ℂ) ^ 2 = 1 := by
        have hdv : δ_of v hv diagUnit = 1 ∨ δ_of v hv diagUnit = -1 := (hspec v hv).1 diagUnit
        rcases hdv with hd | hd <;> simp [hd]
      refine sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ (pow_ne_zero 2
        ((conjBool_eq_zero_iff (σ_of e he) (rankOneZ e v)).not.mpr hz)) ?_)
      calc conjBool (σ_of v hv) diagUnit ^ 2 * conjBool (σ_of e he) (rankOneZ e v) ^ 2
          = ((δ_of v hv diagUnit : ℂ) * conjBool (σ_of v hv) diagUnit *
              rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op) ^ 2 := by
            rw [mul_pow, mul_pow, hdsq, one_mul, hsq1]
        _ = conjBool (σ_of e he) diagUnit ^ 2 * conjBool (σ_of e he) (rankOneZ e v) ^ 2 := by
            rw [hsq2]; ring
    by_contra hne
    have hpos : (0 : ℝ) < (√2)⁻¹ := by positivity
    cases hsv : σ_of v hv <;> cases hse : σ_of e he
    · exact hne (hse.trans hsv.symm)
    · rw [hsv, hse] at him_eq; rcases him_eq with h | h
      · have := congrArg Complex.im h; simp [diagUnit] at this; linarith
      · have := congrArg Complex.re h; simp [diagUnit] at this; linarith
    · rw [hsv, hse] at him_eq; rcases him_eq with h | h
      · have := congrArg Complex.im h; simp [diagUnit] at this; linarith
      · have := congrArg Complex.re h; simp [diagUnit] at this; linarith
    · exact hne (hse.trans hsv.symm)
  obtain ⟨u₀, hu₀, _⟩ := exists_nonzero_orth_of_rank_ge_two hrank 0
  let ξ₀ : H := (‖u₀‖⁻¹ : ℂ) • u₀
  have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  let e₀ := rankOne ℂ ξ₀ ξ₀
  have he₀ : e₀ ∈ Umin H := mem_Umin_iff.mpr ⟨ξ₀, ξ₀, hξ₀, hξ₀, rfl⟩
  refine ⟨σ_of e₀ he₀, fun e he ↦ ?_⟩
  have hσ_eq : σ_of e he = σ_of e₀ he₀ := by
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
    obtain ⟨u, hu, h1, h2⟩ := exists_unit_nonorth_two hξ hξ₀
    obtain ⟨w, hw, h3, h4⟩ := exists_unit_nonorth_two hξ₀ hη
    let m := rankOne ℂ u w
    have hm : m ∈ Umin H := mem_Umin_iff.mpr ⟨u, w, hu, hw, rfl⟩
    exact (hσ_nz (mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩) hm
      (by rw [rankOneZ_rankOne]; exact mul_ne_zero h1 h4)).trans
      (hσ_nz hm he₀ (by rw [rankOneZ_rankOne]; exact mul_ne_zero h2 h3))
  exact ⟨δ_of e he, (hspec e he).1, (hspec e he).2.1, (hspec e he).2.2.1,
    fun z ↦ by rw [← hσ_eq]; exact (hspec e he).2.2.2 z⟩

theorem hsDist_fU_pair_dichotomy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f)
    (σ : Bool) {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H)
    (hZ : rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op =
        conjBool σ (rankOneZ e v) ∨
      rankOneZ (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op =
        -conjBool σ (rankOneZ e v)) :
    (hsDist (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op = hsDist e v ∧
      hsDist (f (toSchatten hp0 e)).op (-(f (toSchatten hp0 v)).op) = hsDist e (-v)) ∨
    (hsDist (f (toSchatten hp0 e)).op (f (toSchatten hp0 v)).op = hsDist e (-v) ∧
      hsDist (f (toSchatten hp0 e)).op (-(f (toSchatten hp0 v)).op) = hsDist e v) := by
  set fe := (f (toSchatten hp0 e)).op; set fv := (f (toSchatten hp0 v)).op
  have hfe := fU_mem_Umin hp0 hp1 hf hsurj he; have hfv := fU_mem_Umin hp0 hp1 hf hsurj hv
  have sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by nlinarith
  have hz_neg (a b : H →L[ℂ] H) : rankOneZ a (-b) = -rankOneZ a b := by
    rw [rankOneZ_def, rankOneZ_def, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.operatorTrace_neg]
  rcases hZ with h | h
  · have hre : (rankOneZ fe fv).re = (rankOneZ e v).re := by rw [h, conjBool_re]
    exact Or.inl ⟨sq_eq (hsDist_nonneg _ _) (hsDist_nonneg _ _)
        (by rw [hsDist_sq_eq hfe hfv, hsDist_sq_eq he hv, hre]),
      sq_eq (hsDist_nonneg _ _) (hsDist_nonneg _ _)
        (by rw [hsDist_sq_eq hfe (neg_mem_Umin hfv), hsDist_sq_eq he (neg_mem_Umin hv),
          hz_neg, hz_neg, Complex.neg_re, Complex.neg_re, hre])⟩
  · have hre : (rankOneZ fe fv).re = -(rankOneZ e v).re := by rw [h, Complex.neg_re, conjBool_re]
    exact Or.inr ⟨sq_eq (hsDist_nonneg _ _) (hsDist_nonneg _ _)
        (by rw [hsDist_sq_eq hfe hfv, hsDist_sq_eq he (neg_mem_Umin hv),
          hz_neg, Complex.neg_re, hre]),
      sq_eq (hsDist_nonneg _ _) (hsDist_nonneg _ _)
        (by rw [hsDist_sq_eq hfe (neg_mem_Umin hfv), hsDist_sq_eq he hv,
          hz_neg, Complex.neg_re, hre]; ring)⟩

end LineAction

end Papers.arxiv_2610_13271
