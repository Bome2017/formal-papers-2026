module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.DistGamma2Properties
import Papers.arxiv_2610_06835.QueryModel

/-!
# Worst-Case Recovery for the Distributional Filtered $\gamma_2$ Norm

This module formalizes `lem:max-over-dist` (`max_over_dist`) and `prop:average-to-worst-gamma2`
(`average_to_worst_gamma2`) from Section 4.1 and Appendix D.1 of arXiv:2610.06835: maximizing
`\bar{\gamma}_2^\mu(A | {Z_i})` over input distributions `\mu` recovers the worst-case filtered
`\gamma_2(A | {Z_i})`.
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Worst-case recovery (`lem:max-over-dist`, `prop:average-to-worst-gamma2`) -/

section AverageToWorstGamma2

variable {Dom κ : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Helper: every Hermitian matrix `Γ` on a nonempty finite index set has a unit vector `u` with
`|(uᴴ Γ u)| = opNorm Γ`. -/
private lemma exists_unit_vec_rayleigh_eq_opNorm [Nonempty Dom]
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.IsHermitian) :
    ∃ u : Dom → ℂ, (∑ x : Dom, ‖u x‖ ^ 2 = 1) ∧
      |(star u ⬝ᵥ (Γ *ᵥ u)).re| = opNorm Γ := by
  let V : Matrix Dom Dom ℂ := (hΓ.eigenvectorUnitary : Matrix Dom Dom ℂ)
  let U : Matrix Dom Dom ℂ := Vᴴ
  have hV_mem : V ∈ unitaryGroup Dom ℂ := hΓ.eigenvectorUnitary.prop
  have hU_mul : U * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV_mem
  have hD : U * Γ * Uᴴ = Matrix.diagonal (fun i => (hΓ.eigenvalues i : ℂ)) := by
    have hspec : Γ = V * Matrix.diagonal (fun i => (hΓ.eigenvalues i : ℂ)) * U := by
      simpa [V, U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose]
        using hΓ.spectral_theorem
    calc U * Γ * Uᴴ
        = (U * V) * Matrix.diagonal (fun i => (hΓ.eigenvalues i : ℂ)) * (U * V) := by
          conv_lhs => rw [hspec]
          simp only [U, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hΓ.eigenvalues i : ℂ)) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hop : opNorm Γ = ((Finset.univ.sup fun i => ‖(hΓ.eigenvalues i : ℂ)‖₊ : NNReal) : ℝ) :=
    opNorm_conj_eigenvalues hΓ
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => ‖(hΓ.eigenvalues i : ℂ)‖₊)
  let u : Dom → ℂ := fun x => star (U i₀ x)
  have hu_norm : ∑ x : Dom, ‖u x‖ ^ 2 = 1 := by
    have hUU : U * Uᴴ = 1 := by simpa [U, conjTranspose_conjTranspose] using hU_mul
    have hUU' := congrFun (congrFun hUU i₀) i₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hUU'
    have hre := congrArg Complex.re hUU'
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u, ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hray : star u ⬝ᵥ (Γ *ᵥ u) = (hΓ.eigenvalues i₀ : ℂ) := by
    have hdiag := congrFun (congrFun hD i₀) i₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply_eq] at hdiag
    rw [← hdiag]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, u, star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  refine ⟨u, hu_norm, ?_⟩
  rw [hray, Complex.ofReal_re, hop, hi₀]
  simp

/-- Lemma D.1 (`lem:max-over-dist`): for a nonempty, bounded set `𝒦` of Hermitian matrices
invariant under negation and conjugation by diagonal phase unitaries, maximizing
`sup_{Γ ∈ 𝒦} ⟨Γ, |μ⟩⟨μ|⟩` over all probability distributions `μ` equals `sup_{Γ ∈ 𝒦} ‖Γ‖` and is
attained. -/
theorem max_over_dist [Nonempty Dom]
    {𝒦 : Set (Matrix Dom Dom ℂ)} (hne : 𝒦.Nonempty)
    (hherm : ∀ Γ ∈ 𝒦, Γ.IsHermitian)
    (hneg : ∀ Γ ∈ 𝒦, -Γ ∈ 𝒦)
    (hphase : ∀ (θ : Dom → ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ Γ ∈ 𝒦, (Matrix.diagonal θ)ᴴ * Γ * Matrix.diagonal θ ∈ 𝒦)
    {M : ℝ} (hM : ∀ Γ ∈ 𝒦, opNorm Γ ≤ M) :
    let val : (Dom → ℝ) → ℝ := fun μ => sSup {w : ℝ | ∃ Γ ∈ 𝒦, w = hsInnerRe Γ (distProj μ)}
    sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = val μ} =
      sSup {v : ℝ | ∃ Γ ∈ 𝒦, v = opNorm Γ} ∧
    ∃ μ : Dom → ℝ, IsProbDist μ ∧ val μ = sSup {v : ℝ | ∃ Γ ∈ 𝒦, v = opNorm Γ} := by
  intro val
  have hM_nn : 0 ≤ M := by
    obtain ⟨Γ₀, hΓ₀⟩ := hne
    exact (opNorm_nonneg Γ₀).trans (hM Γ₀ hΓ₀)
  have hbdd_op : BddAbove {v : ℝ | ∃ Γ ∈ 𝒦, v = opNorm Γ} :=
    ⟨M, by rintro v ⟨Γ, hΓ, rfl⟩; exact hM Γ hΓ⟩
  have htr_proj : ∀ μ : Dom → ℝ, IsProbDist μ → (distProj μ).traceNorm = 1 := fun μ hμ => by
    rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef μ)]
    simp only [Matrix.trace, Matrix.diag, distProj_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hμ.1 _), Complex.re_sum, Complex.ofReal_re, hμ.2]
  have hle_op : ∀ (μ : Dom → ℝ), IsProbDist μ → ∀ Γ ∈ 𝒦,
      hsInnerRe Γ (distProj μ) ≤ opNorm Γ := fun μ hμ Γ _ => by
    calc hsInnerRe Γ (distProj μ)
        ≤ ‖hsInner Γ (distProj μ)‖ := Complex.re_le_norm _
      _ ≤ opNorm Γ * (distProj μ).traceNorm := norm_hsInner_le_opNorm_mul_traceNorm _ _
      _ = opNorm Γ := by rw [htr_proj μ hμ, mul_one]
  have hbdd_val : ∀ μ : Dom → ℝ, IsProbDist μ →
      BddAbove {w : ℝ | ∃ Γ ∈ 𝒦, w = hsInnerRe Γ (distProj μ)} := fun μ hμ =>
    ⟨M, by rintro w ⟨Γ, hΓ, rfl⟩; exact (hle_op μ hμ Γ hΓ).trans (hM Γ hΓ)⟩
  have hne_val : ∀ μ : Dom → ℝ,
      {w : ℝ | ∃ Γ ∈ 𝒦, w = hsInnerRe Γ (distProj μ)}.Nonempty := fun μ =>
    let ⟨Γ₀, hΓ₀⟩ := hne; ⟨hsInnerRe Γ₀ (distProj μ), Γ₀, hΓ₀, rfl⟩
  have hbdd_outer : BddAbove {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = val μ} := by
    refine ⟨M, ?_⟩
    rintro v ⟨μ, hμ, rfl⟩
    refine csSup_le (hne_val μ) ?_
    rintro w ⟨Γ, hΓ, rfl⟩
    exact (hle_op μ hμ Γ hΓ).trans (hM Γ hΓ)
  -- Continuity of val on the compact simplex
  have hcont_val : ContinuousOn val {μ : Dom → ℝ | IsProbDist μ} := by
    rw [Metric.continuousOn_iff]
    intro μ hμ ε hε
    have hcont_tr : Continuous (fun ν : Dom → ℝ => (distProj ν - distProj μ).traceNorm) :=
      continuous_traceNorm.comp (continuous_distProj.sub continuous_const)
    have hlim := Metric.continuous_iff.mp hcont_tr μ (ε / (M + 1)) (div_pos hε (by linarith))
    obtain ⟨δ, hδ, hdist⟩ := hlim
    refine ⟨δ, hδ, fun ν hν hδ' => ?_⟩
    have htr_lt : (distProj ν - distProj μ).traceNorm < ε / (M + 1) := by
      have h0 := hdist ν hδ'
      simp only [sub_self, Matrix.traceNorm_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (Matrix.traceNorm_nonneg _)] at h0
      exact h0
    have hdiff_bound : ∀ Γ ∈ 𝒦,
        |hsInnerRe Γ (distProj ν) - hsInnerRe Γ (distProj μ)| ≤
          M * (distProj ν - distProj μ).traceNorm := fun Γ hΓ => by
      have hsub : hsInnerRe Γ (distProj ν) - hsInnerRe Γ (distProj μ) =
          hsInnerRe Γ (distProj ν - distProj μ) := by
        simp only [hsInnerRe_def, hsInner_def, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hsub]
      calc |hsInnerRe Γ (distProj ν - distProj μ)|
          ≤ ‖hsInner Γ (distProj ν - distProj μ)‖ := Complex.abs_re_le_norm _
        _ ≤ opNorm Γ * (distProj ν - distProj μ).traceNorm :=
            norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ ≤ M * (distProj ν - distProj μ).traceNorm :=
            mul_le_mul_of_nonneg_right (hM Γ hΓ) (Matrix.traceNorm_nonneg _)
    have h1 : val ν ≤ val μ + M * (distProj ν - distProj μ).traceNorm := by
      refine csSup_le (hne_val ν) ?_
      rintro w ⟨Γ, hΓ, rfl⟩
      have hle := (abs_sub_le_iff.mp (hdiff_bound Γ hΓ)).1
      have hμ_le := le_csSup (hbdd_val μ hμ) ⟨Γ, hΓ, rfl⟩
      linarith
    have h2 : val μ ≤ val ν + M * (distProj ν - distProj μ).traceNorm := by
      refine csSup_le (hne_val μ) ?_
      rintro w ⟨Γ, hΓ, rfl⟩
      have hle := (abs_sub_le_iff.mp (hdiff_bound Γ hΓ)).2
      have hν_le := le_csSup (hbdd_val ν hν) ⟨Γ, hΓ, rfl⟩
      linarith
    rw [Real.dist_eq, abs_lt]
    have hmul_lt : M * (distProj ν - distProj μ).traceNorm < ε := by
      calc M * (distProj ν - distProj μ).traceNorm
          ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (le_of_lt htr_lt) hM_nn
        _ < (M + 1) * (ε / (M + 1)) := by nlinarith [div_pos hε (by linarith : (0 : ℝ) < M + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    constructor <;> linarith
  -- Attainment of max over the compact probability simplex
  have hne_prob : {μ : Dom → ℝ | IsProbDist μ}.Nonempty := by
    let x₀ : Dom := Classical.arbitrary Dom
    refine ⟨fun x => if x = x₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  obtain ⟨μopt, hμopt, hμopt_max⟩ := isCompact_probDist.exists_isMaxOn hne_prob hcont_val
  have hsup_eq_val : sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = val μ} = val μopt := by
    refine le_antisymm ?_ (le_csSup hbdd_outer ⟨μopt, hμopt, rfl⟩)
    refine csSup_le ⟨val μopt, μopt, hμopt, rfl⟩ ?_
    rintro v ⟨μ, hμ, rfl⟩
    exact hμopt_max hμ
  -- Show val μopt = sSup {opNorm Γ : Γ ∈ 𝒦}
  have heq : val μopt = sSup {v : ℝ | ∃ Γ ∈ 𝒦, v = opNorm Γ} := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_val μopt) ?_
      rintro w ⟨Γ, hΓ, rfl⟩
      exact (hle_op μopt hμopt Γ hΓ).trans (le_csSup hbdd_op ⟨Γ, hΓ, rfl⟩)
    · refine csSup_le (let ⟨Γ₀, hΓ₀⟩ := hne; ⟨opNorm Γ₀, Γ₀, hΓ₀, rfl⟩) ?_
      rintro v ⟨Γ, hΓ, rfl⟩
      obtain ⟨u, hu_norm, hray⟩ := exists_unit_vec_rayleigh_eq_opNorm (hherm Γ hΓ)
      let Γ1 : Matrix Dom Dom ℂ := if 0 ≤ (star u ⬝ᵥ (Γ *ᵥ u)).re then Γ else -Γ
      have hΓ1_mem : Γ1 ∈ 𝒦 := by
        dsimp [Γ1]
        split_ifs
        · exact hΓ
        · exact hneg Γ hΓ
      have hray1 : (star u ⬝ᵥ (Γ1 *ᵥ u)).re = opNorm Γ := by
        dsimp [Γ1]
        split_ifs with hs
        · rw [← hray, abs_of_nonneg hs]
        · push Not at hs
          have hneg_ray : star u ⬝ᵥ ((-Γ) *ᵥ u) = -(star u ⬝ᵥ (Γ *ᵥ u)) := by
            rw [Matrix.neg_mulVec, dotProduct_neg]
          rw [hneg_ray, Complex.neg_re, ← hray, abs_of_neg hs]
      let μ : Dom → ℝ := fun x => ‖u x‖ ^ 2
      have hμ : IsProbDist μ := ⟨fun x => sq_nonneg _, hu_norm⟩
      let θ : Dom → ℂ := fun x => if u x = 0 then 1 else u x / ((‖u x‖ : ℝ) : ℂ)
      have hθ : ∀ x, ‖θ x‖ = 1 := fun x => by
        dsimp [θ]
        split_ifs with h0
        · simp
        · have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr h0
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos),
            div_self (ne_of_gt hpos)]
      have hu_eq : ∀ x, θ x * ((Real.sqrt (μ x) : ℝ) : ℂ) = u x := fun x => by
        simp only [θ, μ, Real.sqrt_sq (norm_nonneg _)]
        split_ifs with h0
        · simp [h0]
        · have hne0 : ((‖u x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          exact div_mul_cancel₀ _ hne0
      let Γ' : Matrix Dom Dom ℂ := (Matrix.diagonal θ)ᴴ * Γ1 * Matrix.diagonal θ
      have hΓ'_mem : Γ' ∈ 𝒦 := hphase θ hθ Γ1 hΓ1_mem
      have hinner_eq : hsInnerRe Γ' (distProj μ) = opNorm Γ := by
        rw [← hray1]
        rw [hsInnerRe_def]
        congr 1
        rw [hsInner_eq_sum, Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        have hΓ'_herm := hherm Γ' hΓ'_mem
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hΓ'xy := congrFun (congrFun hΓ'_herm.eq x) y
        simp only [conjTranspose_apply] at hΓ'xy
        have hent : Γ' x y = star (θ x) * Γ1 x y * θ y := by
          simp [Γ', Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hΓ'xy, hent, distProj_apply, ← hu_eq x, ← hu_eq y, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        ring
      calc opNorm Γ
          = hsInnerRe Γ' (distProj μ) := hinner_eq.symm
        _ ≤ val μ := le_csSup (hbdd_val μ hμ) ⟨Γ', hΓ'_mem, rfl⟩
        _ ≤ val μopt := hμopt_max hμ
  exact ⟨hsup_eq_val.trans heq, μopt, hμopt, heq⟩

/-- Proposition 4.3 (`prop:average-to-worst-gamma2`): maximizing `\bar{γ}_2^μ(A | {Z_i})` over
all probability distributions `μ` recovers the worst-case filtered `γ_2(A | {Z_i})`, and the
maximum is attained. -/
theorem average_to_worst_gamma2 [Nonempty Dom] [Finite κ]
    {A : Matrix Dom Dom ℂ} (hA : A.IsHermitian)
    {Z : κ → Matrix Dom Dom ℂ} (hZ_herm : ∀ i : κ, (Z i).IsHermitian)
    (hZ_real : ∀ i : κ, IsRealMatrix (Z i))
    (hcov : FiltersCover A Z) :
    sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distGamma2 μ A Z} =
      filteredGamma2 A Z ∧
    ∃ μ : Dom → ℝ, IsProbDist μ ∧ distGamma2 μ A Z = filteredGamma2 A Z := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let 𝒦 : Set (Matrix Dom Dom ℂ) :=
    {K | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧ (∀ i : κ, opNorm (Γ ⊙ Z i) ≤ 1) ∧
      K = Γ ⊙ matConj A}
  have hcov_conj : FiltersCover (matConj A) Z := fun x y h =>
    hcov x y (by simpa [matConj_apply] using h)
  have hcov_supp : ∀ μ : Dom → ℝ, FiltersCoverSupport μ A Z := fun _ x y _ _ h => hcov x y h
  have hK_ne : 𝒦.Nonempty := ⟨0, 0, isHermitian_zero, fun _ => by simp, by ext x y; simp⟩
  have hK_herm : ∀ K ∈ 𝒦, K.IsHermitian := by
    rintro K ⟨Γ, hΓ, _, rfl⟩
    ext x y
    have h1 := congrFun (congrFun hΓ.eq x) y
    have h2 := congrFun (congrFun (matConj_isHermitian hA).eq x) y
    simp only [conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
    rw [h1, h2]
  have hK_neg : ∀ K ∈ 𝒦, -K ∈ 𝒦 := by
    rintro K ⟨Γ, hΓ, hfeas, rfl⟩
    refine ⟨-Γ, hΓ.neg, fun i => ?_, by ext x y; simp [Matrix.hadamard_apply]⟩
    have heq : (-Γ) ⊙ Z i = -(Γ ⊙ Z i) := by ext x y; simp [Matrix.hadamard_apply]
    rw [heq, opNorm_neg]
    exact hfeas i
  have hK_phase : ∀ (θ : Dom → ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ K ∈ 𝒦, (Matrix.diagonal θ)ᴴ * K * Matrix.diagonal θ ∈ 𝒦 := by
    rintro θ hθ K ⟨Γ, hΓ, hfeas, rfl⟩
    let D := Matrix.diagonal θ
    have hD_conj : Dᴴ = Matrix.diagonal (fun x => star (θ x)) := by
      simp [D, Matrix.diagonal_conjTranspose, Pi.star_def]
    have hD_mem : D ∈ unitaryGroup Dom ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hD_conj,
        Matrix.diagonal_mul_diagonal]
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hxy
      · subst hxy
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ x]
        norm_num
      · rfl
    have hD'_mem : Dᴴ ∈ unitaryGroup Dom ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hD_mem
    let Γ' := Dᴴ * Γ * D
    have hΓ'_herm : Γ'.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hΓ.eq, ← Matrix.mul_assoc]
    have hdiag_had : ∀ X : Matrix Dom Dom ℂ,
        (Dᴴ * Γ * D) ⊙ X = Dᴴ * (Γ ⊙ X) * D := fun X => by
      ext x y
      simp only [hD_conj, D, Matrix.hadamard_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    refine ⟨Γ', hΓ'_herm, fun i => ?_, (hdiag_had (matConj A)).symm⟩
    rw [hdiag_had (Z i), opNorm_unitary_mul_right hD_mem, opNorm_unitary_mul_left hD'_mem]
    exact hfeas i
  have hK_bdd : ∀ K ∈ 𝒦, opNorm K ≤ filteredGamma2 A Z := by
    rintro K ⟨Γ, _, hfeas, rfl⟩
    rw [← filteredGamma2_matConj hZ_real hcov]
    exact le_csSup (filteredGamma2_bddAbove hcov_conj) ⟨Γ, hfeas, rfl⟩
  -- Match val μ from max_over_dist with distGamma2 μ A Z
  have hval_eq : ∀ μ : Dom → ℝ, IsProbDist μ →
      sSup {w : ℝ | ∃ K ∈ 𝒦, w = hsInnerRe K (distProj μ)} = distGamma2 μ A Z := fun μ hμ => by
    rw [distGamma2_eq_hermitian_sSup hμ hA hZ_herm (hcov_supp μ)]
    congr 1
    ext w
    constructor
    · rintro ⟨K, ⟨Γ, hΓ, hfeas, rfl⟩, rfl⟩
      refine ⟨Γ, hΓ, hfeas, ?_⟩
      rw [hsInnerRe_def]; congr 1
      rw [hsInner_eq_sum, hsInner_eq_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.hadamard_apply, matConj_apply, star_mul', star_star]
      ring
    · rintro ⟨Γ, hΓ, hfeas, rfl⟩
      refine ⟨Γ ⊙ matConj A, ⟨Γ, hΓ, hfeas, rfl⟩, ?_⟩
      rw [hsInnerRe_def]; congr 1
      rw [hsInner_eq_sum, hsInner_eq_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.hadamard_apply, matConj_apply, star_mul', star_star]
      ring
  obtain ⟨hmax_eq, μopt, hμopt, hμopt_eq⟩ :=
    max_over_dist hK_ne hK_herm hK_neg hK_phase hK_bdd
  have hset_eq : {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distGamma2 μ A Z} =
      {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
        v = sSup {w : ℝ | ∃ K ∈ 𝒦, w = hsInnerRe K (distProj μ)}} := by
    ext v; constructor
    · rintro ⟨μ, hμ, rfl⟩; exact ⟨μ, hμ, (hval_eq μ hμ).symm⟩
    · rintro ⟨μ, hμ, rfl⟩; exact ⟨μ, hμ, hval_eq μ hμ⟩
  -- Upper bound: sSup {opNorm K : K ∈ 𝒦} ≤ filteredGamma2 A Z
  have hle_filt : sSup {v : ℝ | ∃ K ∈ 𝒦, v = opNorm K} ≤ filteredGamma2 A Z := by
    refine csSup_le (let ⟨K₀, hK₀⟩ := hK_ne; ⟨opNorm K₀, K₀, hK₀, rfl⟩) ?_
    rintro v ⟨K, hK, rfl⟩
    exact hK_bdd K hK
  -- Lower bound via Sion's minimax theorem on the SDP primal decompositions
  let L : Set (Dom → ℝ) := {μ | IsProbDist μ}
  let R : Set ((κ → Matrix Dom Dom ℂ) × (κ → Matrix Dom Dom ℂ)) :=
    {pq | (∀ i : κ, (pq.1 i).PosSemidef) ∧ (∀ i : κ, (pq.2 i).PosSemidef) ∧
      A = ∑ i : κ, (pq.1 i - pq.2 i) ⊙ Z i}
  let μu : Dom → ℝ := fun _ => (Fintype.card Dom : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < (Fintype.card Dom : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμu : IsProbDist μu := ⟨fun _ => inv_nonneg.mpr (le_of_lt hcard_pos), by simp [μu]⟩
  have hR_ne : R.Nonempty := by
    obtain ⟨_, P₀, Q₀, hP₀, hQ₀, hPQ₀, _⟩ :=
      distGamma2_sdp_duality hμu hA hZ_herm hZ_real (hcov_supp μu)
    let c : ℝ := (Fintype.card Dom : ℝ)
    have hc_nn : (0 : ℂ) ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨le_of_lt hcard_pos, rfl⟩
    refine ⟨(fun i => (c : ℂ) • P₀ i, fun i => (c : ℂ) • Q₀ i),
      fun i => (hP₀ i).smul hc_nn,
      fun i => (hQ₀ i).smul hc_nn, ?_⟩
    ext x y
    have hxy := congrFun (congrFun hPQ₀ x) y
    simp only [Matrix.hadamard_apply, distProj_apply, μu, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr (le_of_lt hcard_pos)), Matrix.sum_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
    have hmul : A x y * ((c⁻¹ : ℝ) : ℂ) * ((c : ℝ) : ℂ) =
        (∑ i : κ, (↑c * P₀ i x y - ↑c * Q₀ i x y) * Z i x y) := by
      rw [hxy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hcard_pos),
      Complex.ofReal_one, mul_one] at hmul
    exact hmul
  have hR_conv : Convex ℝ R := by
    rintro ⟨P₁, Q₁⟩ ⟨hP₁, hQ₁, hA₁⟩ ⟨P₂, Q₂⟩ ⟨hP₂, hQ₂, hA₂⟩ a b ha hb hab
    have ha_c : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
    have hb_c : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨hb, rfl⟩
    refine ⟨fun i => by simpa [Complex.real_smul] using ((hP₁ i).smul ha_c).add ((hP₂ i).smul hb_c),
      fun i => by simpa [Complex.real_smul] using ((hQ₁ i).smul ha_c).add ((hQ₂ i).smul hb_c), ?_⟩
    ext x y
    have h1 := congrFun (congrFun hA₁ x) y
    have h2 := congrFun (congrFun hA₂ x) y
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul] at h1 h2 ⊢
    calc A x y = ((a + b : ℝ) : ℂ) * A x y := by rw [hab, Complex.ofReal_one, one_mul]
      _ = (a : ℂ) * A x y + (b : ℂ) * A x y := by rw [Complex.ofReal_add, add_mul]
      _ = (a : ℂ) * (∑ i : κ, (P₁ i x y - Q₁ i x y) * Z i x y) +
            (b : ℂ) * (∑ i : κ, (P₂ i x y - Q₂ i x y) * Z i x y) :=
          congrArg₂ (· + ·) (congrArg ((a : ℂ) * ·) h1) (congrArg ((b : ℂ) * ·) h2)
      _ = ∑ i : κ, ((↑a * P₁ i x y + ↑b * P₂ i x y - (↑a * Q₁ i x y + ↑b * Q₂ i x y)) *
            Z i x y) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  let f : (Dom → ℝ) → ((κ → Matrix Dom Dom ℂ) × (κ → Matrix Dom Dom ℂ)) → ℝ := fun μ pq =>
    ∑ x : Dom, μ x * ∑ i : κ, ((pq.1 i x x).re + (pq.2 i x x).re)
  have hf_nn : ∀ μ ∈ L, ∀ pq ∈ R, 0 ≤ f μ pq := fun μ hμ pq ⟨hP, hQ, _⟩ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (Finset.sum_nonneg fun i _ =>
      add_nonneg (Complex.nonneg_iff.mp (hP i).diag_nonneg).1
        (Complex.nonneg_iff.mp (hQ i).diag_nonneg).1)
  have hf_cont_l : ∀ pq ∈ R, ContinuousOn (fun μ => f μ pq) L := fun pq _ =>
    (by fun_prop : Continuous (fun μ => f μ pq)).continuousOn
  have hf_cont_r : ∀ μ ∈ L, ContinuousOn (fun pq => f μ pq) R := fun μ _ =>
    (by fun_prop : Continuous (fun pq => f μ pq)).continuousOn
  have hf_conc_l : ∀ pq ∈ R, ConcaveOn ℝ L (fun μ => f μ pq) := fun pq _ => by
    refine ⟨convex_probDist, fun μ₁ _ μ₂ _ a b _ _ _ => le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hf_conv_r : ∀ μ ∈ L, ConvexOn ℝ R (fun pq => f μ pq) := fun μ _ => by
    refine ⟨hR_conv, fun pq₁ _ pq₂ _ a b _ _ _ => le_of_eq ?_⟩
    simp only [f, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∑ i : κ, (a * (pq₁.1 i x x).re + b * (pq₂.1 i x x).re +
        (a * (pq₁.2 i x x).re + b * (pq₂.2 i x x).re)) =
        a * (∑ i : κ, ((pq₁.1 i x x).re + (pq₁.2 i x x).re)) +
        b * (∑ i : κ, ((pq₂.1 i x x).re + (pq₂.2 i x x).re)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hinner]; ring
  have hL_ne : L.Nonempty := ⟨μu, hμu⟩
  have hSion := (sion_minimax_real hL_ne convex_probDist isCompact_probDist hR_ne hR_conv
    (fun pq hpq => (hf_cont_l pq hpq).upperSemicontinuousOn)
    (fun pq hpq => (hf_conc_l pq hpq).quasiconcaveOn)
    (fun μ hμ => (hf_cont_r μ hμ).lowerSemicontinuousOn)
    (fun μ hμ => (hf_conv_r μ hμ).quasiconvexOn)
    (fun μ hμ => ⟨0, by rintro _ ⟨pq, hpq, rfl⟩; exact hf_nn μ hμ pq hpq⟩)).2
  let V : ℝ := sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distGamma2 μ A Z}
  have hV_eq_opt : V = distGamma2 μopt A Z := by
    dsimp only [V]
    dsimp only at hμopt_eq
    rw [hset_eq, hmax_eq, ← hμopt_eq, hval_eq μopt hμopt]
  have hV_ge_all : ∀ μ ∈ L, distGamma2 μ A Z ≤ V := fun μ hμ => by
    have hbddV : BddAbove {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distGamma2 μ A Z} := by
      refine ⟨filteredGamma2 A Z, ?_⟩
      rintro v ⟨ν, hν, rfl⟩
      rw [← hval_eq ν hν]
      refine csSup_le (let ⟨K₀, hK₀⟩ := hK_ne; ⟨hsInnerRe K₀ (distProj ν), K₀, hK₀, rfl⟩) ?_
      rintro w ⟨K, hK, rfl⟩
      calc hsInnerRe K (distProj ν) ≤ ‖hsInner K (distProj ν)‖ := Complex.re_le_norm _
        _ ≤ opNorm K * (distProj ν).traceNorm := norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ = opNorm K := by
            rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef ν)]
            simp only [Matrix.trace, Matrix.diag, distProj_apply, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hν.1 _), Complex.re_sum, Complex.ofReal_re, hν.2, mul_one]
        _ ≤ filteredGamma2 A Z := hK_bdd K hK
    exact le_csSup hbddV ⟨μ, hμ, rfl⟩
  -- Upper bound on LHS of Sion: for every μ ∈ L, sInf_{pq ∈ R} f μ pq ≤ V
  have hLHS_le : sSup ((fun μ => sInf (f μ '' R)) '' L) ≤ V := by
    refine csSup_le ⟨_, μu, hμu, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    suffices hfor : ∀ t : ℝ, 0 < t → t < 1 →
        sInf (f μ '' R) ≤ (1 - t)⁻¹ * V by
      by_contra hlt
      push Not at hlt
      set S0 := sInf (f μ '' R)
      have hVnn : 0 ≤ V := (distGamma2_nonneg hμu (hcov_supp μu)).trans (hV_ge_all μu hμu)
      have hgap : 0 < S0 - V := by linarith
      let t : ℝ := min (1 / 2) ((S0 - V) / (2 * (V + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgap (by linarith))
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1mt_pos : 0 < 1 - t := by linarith
      have h1mt_ge : 1 / 2 ≤ 1 - t := by linarith [min_le_left (1 / 2) ((S0 - V) / (2 * (V + 1)))]
      have ht_le : t ≤ (S0 - V) / (2 * (V + 1)) := min_le_right _ _
      have hbound := hfor t ht_pos ht_lt1
      have hcontra : (1 - t)⁻¹ * V < S0 := by
        have h1 : (1 - t)⁻¹ * V - V = (t / (1 - t)) * V := by
          have hne : 1 - t ≠ 0 := ne_of_gt h1mt_pos
          field_simp [hne]; ring
        have h2 : (t / (1 - t)) * V < S0 - V := by
          have hdiv : t / (1 - t) ≤ 2 * t := by
            rw [div_le_iff₀ h1mt_pos]; nlinarith
          have h2t : 2 * t * V ≤ ((S0 - V) / (V + 1)) * V := by
            have hle1 : 2 * t ≤ (S0 - V) / (V + 1) := by
              have hpos1 : 0 < V + 1 := by linarith
              rw [le_div_iff₀ hpos1]
              have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (V + 1))).mp ht_le
              linarith
            exact mul_le_mul_of_nonneg_right hle1 hVnn
          have hfrac : ((S0 - V) / (V + 1)) * V < S0 - V := by
            have hpos1 : 0 < V + 1 := by linarith
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos1]
            nlinarith
          calc (t / (1 - t)) * V ≤ (2 * t) * V := mul_le_mul_of_nonneg_right hdiv hVnn
            _ ≤ ((S0 - V) / (V + 1)) * V := h2t
            _ < S0 - V := hfrac
        linarith
      linarith
    intro t ht_pos ht_lt1
    have h1mt_pos : 0 < 1 - t := by linarith
    let ν : Dom → ℝ := fun x => (1 - t) * μ x + t * μu x
    have hν : IsProbDist ν := convex_probDist hμ hμu (le_of_lt h1mt_pos) (le_of_lt ht_pos) (by ring)
    have hν_pos : ∀ x : Dom, 0 < ν x := fun x => by
      have h1 : 0 ≤ (1 - t) * μ x := mul_nonneg (le_of_lt h1mt_pos) (hμ.1 x)
      have h2 : 0 < t * μu x := mul_pos ht_pos (inv_pos.mpr hcard_pos)
      linarith
    obtain ⟨_, P, Q, hP, hQ, hPQ_eq, hPQ_val⟩ :=
      distGamma2_sdp_duality hν hA hZ_herm hZ_real (hcov_supp ν)
    let dvec : Dom → ℂ := fun x => (((Real.sqrt (ν x))⁻¹ : ℝ) : ℂ)
    let D : Matrix Dom Dom ℂ := Matrix.diagonal dvec
    have hD_herm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; ext x; simp [dvec]
    let P' : κ → Matrix Dom Dom ℂ := fun i => D * P i * D
    let Q' : κ → Matrix Dom Dom ℂ := fun i => D * Q i * D
    have hP'_psd : ∀ i, (P' i).PosSemidef := fun i => by
      simpa [P', hD_herm.eq] using (hP i).conjTranspose_mul_mul_same D
    have hQ'_psd : ∀ i, (Q' i).PosSemidef := fun i => by
      simpa [Q', hD_herm.eq] using (hQ i).conjTranspose_mul_mul_same D
    have hPQ'_mem : (P', Q') ∈ R := by
      refine ⟨hP'_psd, hQ'_psd, ?_⟩
      ext x y
      have hxy := congrFun (congrFun hPQ_eq x) y
      simp only [Matrix.hadamard_apply, distProj_apply, Matrix.sum_apply, Matrix.sub_apply] at hxy
      have hden_ne : ((Real.sqrt (ν x) : ℝ) : ℂ) * ((Real.sqrt (ν y) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hν_pos x))))
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hν_pos y))))
      have hmul : A x y * (((Real.sqrt (ν x) : ℝ) : ℂ) * ((Real.sqrt (ν y) : ℝ) : ℂ)) =
          (∑ i : κ, (P' i - Q' i) ⊙ Z i) x y *
            (((Real.sqrt (ν x) : ℝ) : ℂ) * ((Real.sqrt (ν y) : ℝ) : ℂ)) := by
        rw [hxy]
        simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply, P', Q', D,
          Matrix.diagonal_mul, Matrix.mul_diagonal, dvec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hx0 : ((Real.sqrt (ν x) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hν_pos x)))
        have hy0 : ((Real.sqrt (ν y) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hν_pos y)))
        rw [Complex.ofReal_inv, Complex.ofReal_inv]
        field_simp [hx0, hy0]
      exact mul_right_cancel₀ hden_ne hmul
    have hf_ν : f ν (P', Q') = distGamma2 ν A Z := by
      rw [← hPQ_val]
      simp only [f, P', Q', D, Matrix.trace, Matrix.diag, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, dvec, Complex.re_sum, Complex.add_re]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : (Real.sqrt (ν x))⁻¹ * (Real.sqrt (ν x))⁻¹ = (ν x)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (hν.1 x)]
      have hre : ∀ X : Matrix Dom Dom ℂ,
          ((((Real.sqrt (ν x))⁻¹ : ℝ) : ℂ) * X x x * (((Real.sqrt (ν x))⁻¹ : ℝ) : ℂ)).re =
            (ν x)⁻¹ * (X x x).re := fun X => by
        have h1 : (((Real.sqrt (ν x))⁻¹ : ℝ) : ℂ) * X x x * (((Real.sqrt (ν x))⁻¹ : ℝ) : ℂ) =
            ((ν x)⁻¹ : ℝ) * X x x := by
          rw [← hsq, Complex.ofReal_mul]; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre (P i), hre (Q i)]
      have hne : ν x ≠ 0 := ne_of_gt (hν_pos x)
      field_simp [hne]
    have hf_μ_le : f μ (P', Q') ≤ (1 - t)⁻¹ * f ν (P', Q') := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ ∑ i : κ, ((P' i x x).re + (Q' i x x).re) :=
        Finset.sum_nonneg fun i _ =>
          add_nonneg (Complex.nonneg_iff.mp (hP'_psd i).diag_nonneg).1
            (Complex.nonneg_iff.mp (hQ'_psd i).diag_nonneg).1
      have hμx_le : μ x ≤ (1 - t)⁻¹ * ν x := by
        have h1 : (1 - t) * μ x ≤ ν x := by
          dsimp [ν]; linarith [mul_nonneg (le_of_lt ht_pos) (hμu.1 x)]
        rw [← inv_mul_cancel_left₀ (ne_of_gt h1mt_pos) (μ x)]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt h1mt_pos))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hμx_le hnn
    have hbdd_f : BddBelow (f μ '' R) :=
      ⟨0, by rintro _ ⟨pq, hpq, rfl⟩; exact hf_nn μ hμ pq hpq⟩
    have hle_inf := csInf_le hbdd_f ⟨(P', Q'), hPQ'_mem, rfl⟩
    have hV_bound : f ν (P', Q') ≤ V := by rw [hf_ν]; exact hV_ge_all ν hν
    calc sInf (f μ '' R) ≤ f μ (P', Q') := hle_inf
      _ ≤ (1 - t)⁻¹ * f ν (P', Q') := hf_μ_le
      _ ≤ (1 - t)⁻¹ * V := mul_le_mul_of_nonneg_left hV_bound (inv_nonneg.mpr (le_of_lt h1mt_pos))
  -- Lower bound on RHS of Sion: for every pq ∈ R, filteredGamma2 A Z ≤ sSup_{μ ∈ L} f μ pq
  have hRHS_ge : filteredGamma2 A Z ≤
      sInf ((fun pq => sSup ((fun μ => f μ pq) '' L)) '' R) := by
    refine le_csInf ⟨_, hR_ne.some, hR_ne.some_mem, rfl⟩ ?_
    rintro _ ⟨⟨P, Q⟩, ⟨hP, hQ, hdecomp⟩, rfl⟩
    set C := sSup ((fun μ => f μ (P, Q)) '' L)
    have hC_ge : ∀ x : Dom, ∑ i : κ, ((P i x x).re + (Q i x x).re) ≤ C := fun x => by
      let δx : Dom → ℝ := fun y => if y = x then 1 else 0
      have hδx : δx ∈ L := ⟨fun y => by dsimp [δx]; split_ifs <;> norm_num, by simp [δx]⟩
      have hC_le : f δx (P, Q) ≤ C :=
        le_csSup ⟨∑ z : Dom, ∑ i : κ, ((P i z z).re + (Q i z z).re), by
        rintro _ ⟨μ, hμ, rfl⟩
        refine Finset.sum_le_sum fun z _ => ?_
        have hμz : μ z ≤ 1 := by
          have := Finset.single_le_sum (fun y _ => hμ.1 y) (Finset.mem_univ z); linarith [hμ.2]
        have hnn : 0 ≤ ∑ i : κ, ((P i z z).re + (Q i z z).re) :=
          Finset.sum_nonneg fun i _ =>
            add_nonneg (Complex.nonneg_iff.mp (hP i).diag_nonneg).1
              (Complex.nonneg_iff.mp (hQ i).diag_nonneg).1
        simpa using mul_le_mul_of_nonneg_right hμz hnn⟩ ⟨δx, hδx, rfl⟩
      have hf_val : f δx (P, Q) = ∑ i : κ, ((P i x x).re + (Q i x x).re) := by
        simp [f, δx]
      linarith
    have hC_nn : 0 ≤ C := by
      let x₀ : Dom := Classical.arbitrary Dom
      exact (Finset.sum_nonneg fun i _ =>
        add_nonneg (Complex.nonneg_iff.mp (hP i).diag_nonneg).1
          (Complex.nonneg_iff.mp (hQ i).diag_nonneg).1).trans (hC_ge x₀)
    -- Build vector factorization of A from P, Q via Gram realizations
    choose a ha_gram using fun i => exists_gram_vectors (hP i)
    choose b hb_gram using fun i => exists_gram_vectors (hQ i)
    let u : κ → Dom → EuclideanSpace ℂ (Dom ⊕ Dom) := fun i x =>
      WithLp.toLp 2 fun s =>
        match s with
        | Sum.inl k => (a i x).ofLp k
        | Sum.inr k => (b i x).ofLp k
    let v : κ → Dom → EuclideanSpace ℂ (Dom ⊕ Dom) := fun i y =>
      WithLp.toLp 2 fun s =>
        match s with
        | Sum.inl k => (a i y).ofLp k
        | Sum.inr k => -((b i y).ofLp k)
    have huv_inner : ∀ i x y, inner ℂ (u i x) (v i y) = P i x y - Q i x y := fun i x y => by
      rw [inner_eq_star_dotProduct_left, dotProduct, Fintype.sum_sum_type]
      have h1 : ∑ k : Dom, star ((a i x).ofLp k) * (a i y).ofLp k = P i x y := by
        simpa [inner_eq_star_dotProduct_left, dotProduct] using ha_gram i x y
      have h2 : ∑ k : Dom, star ((b i x).ofLp k) * (-(b i y).ofLp k) = -Q i x y := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
        congr 1
        simpa [inner_eq_star_dotProduct_left, dotProduct] using hb_gram i x y
      change (∑ k : Dom, star ((a i x).ofLp k) * (a i y).ofLp k) +
        (∑ k : Dom, star ((b i x).ofLp k) * (-(b i y).ofLp k)) = P i x y - Q i x y
      rw [h1, h2, sub_eq_add_neg]
    have hA_fac : ∀ x y : Dom, A x y = ∑ i : κ, Z i x y * inner ℂ (u i x) (v i y) := fun x y => by
      have hxy := congrFun (congrFun hdecomp x) y
      rw [hxy]
      simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun i _ => by rw [huv_inner i x y, mul_comm]
    have hu_norm : ∀ x : Dom, ∑ i : κ, ‖u i x‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := fun x => by
      rw [Real.sq_sqrt hC_nn]
      refine le_trans ?_ (hC_ge x)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have ha_n : ∑ k : Dom, ‖(a i x).ofLp k‖ ^ 2 = (P i x x).re := by
        rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (ha_gram i x x)
      have hb_n : ∑ k : Dom, ‖(b i x).ofLp k‖ ^ 2 = (Q i x x).re := by
        rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (hb_gram i x x)
      change (∑ k : Dom, ‖(a i x).ofLp k‖ ^ 2) + (∑ k : Dom, ‖(b i x).ofLp k‖ ^ 2) =
        (P i x x).re + (Q i x x).re
      rw [ha_n, hb_n]
    have hv_norm : ∀ y : Dom, ∑ i : κ, ‖v i y‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := fun y => by
      rw [Real.sq_sqrt hC_nn]
      refine le_trans ?_ (hC_ge y)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have ha_n : ∑ k : Dom, ‖(a i y).ofLp k‖ ^ 2 = (P i y y).re := by
        rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (ha_gram i y y)
      have hb_n : ∑ k : Dom, ‖(b i y).ofLp k‖ ^ 2 = (Q i y y).re := by
        rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (hb_gram i y y)
      change (∑ k : Dom, ‖(a i y).ofLp k‖ ^ 2) + (∑ k : Dom, ‖-(b i y).ofLp k‖ ^ 2) =
        (P i y y).re + (Q i y y).re
      simp only [norm_neg, ha_n, hb_n]
    refine csSup_le ⟨0, 0, fun _ => by simp, by simp⟩ ?_
    rintro val ⟨Γ, hΓ, rfl⟩
    have hbound := opNorm_hadamard_le_of_filtered_vec_factor A Γ Z u v
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hu_norm hv_norm hA_fac hΓ
    rwa [Real.mul_self_sqrt hC_nn] at hbound
  -- Combine Sion minimax with hLHS_le and hRHS_ge: filteredGamma2 A Z ≤ V!
  have hge_filt : filteredGamma2 A Z ≤ V := by linarith [hSion]
  have hV_eq : V = filteredGamma2 A Z :=
    le_antisymm (by dsimp only [V]; rw [hset_eq, hmax_eq]; exact hle_filt) hge_filt
  exact ⟨hV_eq, μopt, hμopt, hV_eq_opt.symm.trans hV_eq⟩

end AverageToWorstGamma2

end Papers.arxiv_2610_06835
