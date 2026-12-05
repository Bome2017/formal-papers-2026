module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.GrassmannianBundle

import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Mutual Absolute Continuity of Bundle and Haar Grassmannian Measures

Verifies the Beta distributions of `‖P (verticalUnit n)‖²` under $\gamma_{n+1, m}$ and
$\lambda_{n+1, m}$, proves the $\lambda_{n+1, m}$ collar exhaustion `\eqref{G-H}`, and establishes
Lemma 5.2 (mutual absolute continuity $\lambda_{n+1, m} \sim \gamma_{n+1, m}$) for $2 \le m \le n$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_compl_iUnion_bundleCollar_eq_zero`:
  open collar exhaustion modulo $\lambda_{n+1, m}$-null sets.
- `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_eq_zero_iff`,
  `Papers.arxiv_2606_27191.ae_bundleGrassmannianMeasure_iff`: mutual absolute continuity
  $\lambda_{n+1, m} \sim \gamma_{n+1, m}$ (Lemma 5.2).

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 5 (`\label{Projections onto general subspaces}`, `lines 466–482`): collar exhaustion
    `\eqref{G-H}` and Lemma 5.2 mutual absolute continuity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m

private lemma starProjection_congr_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h; rfl

private lemma map_norm_sq_verticalUnit_grassmannianMeasure {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (grassmannianMeasure (n + 1) m (by omega)).map
        (fun P ↦ ‖P.1 (verticalUnit n)‖ ^ 2) =
      betaMeasure ((m : ℝ) / 2) (((n + 1 - m : ℕ) : ℝ) / 2) :=
  MeasureTheory.map_norm_apply_sq_grassmannianMeasure hm1 (by omega)
    ⟨verticalUnit n, by simp⟩

private lemma map_norm_sq_verticalUnit_bundleGrassmannianMeasure {n m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (bundleGrassmannianMeasure n m hm2 hmn).map
        (fun P ↦ ‖P.1 (verticalUnit n)‖ ^ 2) =
      betaMeasure (1 / 2) (((n + 1 - m : ℕ) : ℝ) / 2) := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  let v₀ : orthSubspace W₀ := ⟨verticalUnit n, verticalUnit_mem_orthSubspace W₀⟩
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hfin_val : Module.finrank ℝ (orthSubspace W₀) = n + 1 - (m - 1) :=
    finrank_orthSubspace (by omega) W₀
  have hfin2 : 2 ≤ Module.finrank ℝ (orthSubspace W₀) := by omega
  have hfin_sub : Module.finrank ℝ (orthSubspace W₀) - 1 = n + 1 - m := by omega
  have hfin_eq : ((Module.finrank ℝ (orthSubspace W₀) : ℝ) - 1) / 2 =
      ((n + 1 - m : ℕ) : ℝ) / 2 := by
    have h1 : (Module.finrank ℝ (orthSubspace W₀) : ℝ) - 1 =
        ((Module.finrank ℝ (orthSubspace W₀) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1, hfin_sub]
  have hcont_T : Continuous fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ ^ 2 :=
    ((isBoundedBilinearMap_apply.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).norm).pow 2
  have hcomp : (fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ ^ 2) ∘
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : orthSubspace W₀) 1 ↦
        orthConjProj (liftOrth p.1) (planeFromPair (by omega) W₀ p.2)) =
      (fun e₀ : sphere (0 : orthSubspace W₀) 1 ↦ ⟪v₀, (e₀ : orthSubspace W₀)⟫_ℝ ^ 2) ∘
        Prod.snd := by
    funext ⟨Q, e₀⟩
    simp only [Function.comp_apply, orthConjProj_apply]
    have hsymm :
        (orthToLinearIsometryEquiv (liftOrth Q)).symm (verticalUnit n) = verticalUnit n := by
      rw [← LinearIsometryEquiv.coe_inv, ← map_inv, ← map_inv]
      exact orthToLinearIsometryEquiv_liftOrth_verticalUnit (Q⁻¹)
    rw [hsymm, LinearIsometryEquiv.norm_map, norm_planeFromPair_verticalUnit, sq_abs,
      ← inner_verticalUnit_left]
    rfl
  have hm_sq : Measurable fun e₀ : sphere (0 : orthSubspace W₀) 1 ↦
      ⟪v₀, (e₀ : orthSubspace W₀)⟫_ℝ ^ 2 :=
    ((continuous_const.inner continuous_subtype_val).pow 2).measurable
  rw [bundleGrassmannianMeasure_def,
    Measure.map_map hcont_T.measurable (measurable_bundleParamMap n m hm2 hmn), hcomp,
    ← Measure.map_map hm_sq measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    TauCeti.Probability.map_sq_inner_uniformSphereMeasure hfin2 v₀, hv₀_norm, one_pow,
    hfin_eq]
  simp

/-- Collar exhaustion `\eqref{G-H}` with respect to $\lambda_{n+1, m}$. -/
theorem bundleGrassmannianMeasure_compl_iUnion_bundleCollar_eq_zero {n m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    bundleGrassmannianMeasure n m hm2 hmn
      (Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1))) = 0 := by
  have hae : ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
      ‖P.1 (verticalUnit n)‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hcont_T : Continuous fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ ^ 2 :=
      ((isBoundedBilinearMap_apply.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).norm).pow 2
    have hmap := ae_map_iff (μ := bundleGrassmannianMeasure n m hm2 hmn)
      (f := fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ ^ 2)
      (p := fun s : ℝ ↦ s ∈ Set.Ioo (0 : ℝ) 1)
      hcont_T.measurable.aemeasurable measurableSet_Ioo
    have hIoo : ∀ᵐ s ∂((bundleGrassmannianMeasure n m hm2 hmn).map
        fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ ^ 2), s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [map_norm_sq_verticalUnit_bundleGrassmannianMeasure hm2 hmn]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    exact hmap.mp hIoo
  have hae' : ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
      P ∉ (Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1))) := by
    filter_upwards [hae] with P ⟨h0, h1⟩
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_iUnion, not_exists]
    intro hnot
    have hpos0 : 0 < ‖P.1 (verticalUnit n)‖ := by
      by_contra hle; push Not at hle; rw [le_antisymm hle (norm_nonneg _)] at h0; norm_num at h0
    have hpos1 : 0 < √(1 - ‖P.1 (verticalUnit n)‖ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr h1)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min hpos0 hpos1)
    apply hnot i
    rw [bundleCollar_eq (by omega) (by positivity)]
    refine ⟨hi.trans_le (min_le_left _ _), ?_⟩
    have hi2 : (1 / ((i : ℝ) + 1)) ^ 2 < √(1 - ‖P.1 (verticalUnit n)‖ ^ 2) ^ 2 :=
      pow_lt_pow_left₀ (hi.trans_le (min_le_right _ _)) (by positivity) two_ne_zero
    rwa [Real.sq_sqrt (sub_pos.mpr h1).le] at hi2
  have heq : {P : Grass (n + 1) m |
      ¬ P ∉ (Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1)))} =
      (Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1))) := by
    ext P; simp
  exact heq ▸ ae_iff.mp hae'

private noncomputable def canonVec (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (s : ℝ) : Euc (n + 1) :=
  let v₀ : Euc (n + 1) := spatialIncl (EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ))
  √(max 0 (1 - s)) • v₀ + √(max 0 s) • verticalUnit n

private lemma canonVec_mem_orthSubspace {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) (s : ℝ) :
    canonVec n m hm2 hmn s ∈ orthSubspace (stdCoordProj n (m - 1) (by omega)) := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  let v₀ : Euc (n + 1) := spatialIncl (EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ))
  have hv₀_orth : v₀ ∈ orthSubspace W₀ := by
    rw [mem_orthSubspace_iff, spatialPart_spatialIncl]
    ext j
    rw [stdCoordProj_apply_ofLp, PiLp.single_apply]
    split_ifs with hj1 hj2
    · exact False.elim (Nat.lt_irrefl _ (hj2 ▸ hj1))
    · rfl
    · rfl
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀_orth)
    (Submodule.smul_mem _ _ (verticalUnit_mem_orthSubspace W₀))

private lemma norm_canonVec {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : ‖canonVec n m hm2 hmn s‖ = 1 := by
  have h1 : ‖canonVec n m hm2 hmn s‖ ^ 2 = 1 := by
    have hsp : spatialPart (canonVec n m hm2 hmn s) =
        √(1 - s) • EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ) := by
      simp [canonVec, max_eq_right (sub_nonneg.mpr hs.2.le)]
    have htm : timePart (canonVec n m hm2 hmn s) = √s := by
      simp [canonVec, max_eq_right hs.1.le]
    have hsing : ‖(EuclideanSpace.single (⟨m - 1, by omega⟩ : Fin n) (1 : ℝ) : Euc n)‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    rw [norm_sq_eq_spatial_add_time, hsp, htm, norm_smul, hsing,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one,
      Real.sq_sqrt (sub_pos.mpr hs.2).le, Real.sq_sqrt hs.1.le]
    ring
  exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg (canonVec n m hm2 hmn s)])

private noncomputable def canonSphere (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (s : Ioo (0 : ℝ) 1) : sphere (0 : orthSubspace (stdCoordProj n (m - 1) (by omega))) 1 :=
  ⟨⟨canonVec n m hm2 hmn s.1, canonVec_mem_orthSubspace hm2 hmn s.1⟩,
    by simpa using norm_canonVec hm2 hmn s.2⟩

private noncomputable def canonPlaneAt (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (s : ℝ) :
    Grass (n + 1) m :=
  let W₀ := stdCoordProj n (m - 1) (by omega)
  if hs : s ∈ Ioo (0 : ℝ) 1 then
    planeFromPair (by omega) W₀ (canonSphere n m hm2 hmn ⟨s, hs⟩)
  else
    planeFromPair (by omega) W₀
      ⟨⟨verticalUnit n, verticalUnit_mem_orthSubspace W₀⟩, by simp⟩

private lemma measurable_canonPlaneAt (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    Measurable (canonPlaneAt n m hm2 hmn) := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  have he_cont : Continuous (canonVec n m hm2 hmn) := by unfold canonVec; fun_prop
  have hs_cont : Continuous (canonSphere n m hm2 hmn) :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (he_cont.comp continuous_subtype_val) _) _
  exact Measurable.dite ((continuous_planeFromPair (by omega) W₀).comp hs_cont).measurable
    measurable_const (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))

private lemma exists_orthConjProj_liftOrth_canonPlaneAt {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {P : Grass (n + 1) m} (hP : ‖P.1 (verticalUnit n)‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn (‖P.1 (verticalUnit n)‖ ^ 2)) = P := by
  let s : ℝ := ‖P.1 (verticalUnit n)‖ ^ 2
  have hs0 : 0 < ‖P.1 (verticalUnit n)‖ := by
    by_contra hle; push Not at hle
    have := le_antisymm hle (norm_nonneg _)
    have h0 := hP.1; simp [this] at h0
  have hs1 : ‖P.1 (verticalUnit n)‖ < 1 := by
    have hsq : ‖P.1 (verticalUnit n)‖ ^ 2 < 1 ^ 2 := by simpa [s] using hP.2
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  obtain ⟨W, e, rfl, htime, _, hsp_sq⟩ :=
    exists_planeFromPair_eq_of_norm_proj_verticalUnit_lt (by omega) hs0 hs1
  have htime_sq : ‖(planeFromPair (by omega) W e).1 (verticalUnit n)‖ = √s := by
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hsp_norm : ‖spatialPart e.1.1‖ = √(1 - s) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsp_sq]
  have hsp_pos : 0 < √(1 - s) := Real.sqrt_pos.mpr (sub_pos.mpr hP.2)
  let xW : Euc n := (√(1 - s))⁻¹ • spatialPart e.1.1
  have hxW_norm : ‖xW‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsp_pos.le), hsp_norm,
      inv_mul_cancel₀ hsp_pos.ne']
  have hxW_orth : xW ∈ (LinearMap.range W.1.toLinearMap)ᗮ :=
    Submodule.smul_mem _ _ (spatialPart_mem_orth_range_of_mem_orthSubspace e.1.2)
  let W_sub := LinearMap.range W.1.toLinearMap
  have hW_fin : Module.finrank ℝ W_sub = m - 1 := finrank_range_of_mem_projectionGrassmannian W.2
  let bW : OrthonormalBasis (Fin (m - 1)) ℝ W_sub :=
    (stdOrthonormalBasis ℝ W_sub).reindex (finCongr hW_fin)
  let v_fam : Fin (m - 1) ⊕ Unit → Euc n := Sum.elim
    (fun i ↦ EuclideanSpace.single (Fin.castLE (by omega) i) (1 : ℝ))
    (fun _ ↦ EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ))
  let w_fam : Fin (m - 1) ⊕ Unit → Euc n := Sum.elim (fun i ↦ (bW i).1) (fun _ ↦ xW)
  have hinner : ∀ a b : Fin (m - 1) ⊕ Unit, ⟪v_fam a, v_fam b⟫_ℝ = ⟪w_fam a, w_fam b⟫_ℝ := by
    intro a b
    rcases a with i₁ | _ <;> rcases b with i₂ | _
    · by_cases hij : i₁ = i₂
      · subst hij
        have hbw1 : ‖(bW i₁).1‖ = 1 := by
          change ‖bW i₁‖ = 1; exact bW.orthonormal.1 i₁
        change ⟪EuclideanSpace.single _ (1 : ℝ), EuclideanSpace.single _ (1 : ℝ)⟫_ℝ =
          ⟪(bW i₁).1, (bW i₁).1⟫_ℝ
        rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_left rfl,
          real_inner_self_eq_norm_sq, hbw1, one_pow, mul_one, conj_trivial]
      · have hne : (Fin.castLE (by omega) i₁ : Fin n) ≠ Fin.castLE (by omega) i₂ := fun h ↦
          hij (Fin.castLE_injective (by omega) h)
        have hbw : ⟪(bW i₁).1, (bW i₂).1⟫_ℝ = 0 := by
          change ⟪bW i₁, bW i₂⟫_ℝ = 0; exact bW.orthonormal.2 hij
        change ⟪EuclideanSpace.single _ (1 : ℝ), EuclideanSpace.single _ (1 : ℝ)⟫_ℝ =
          ⟪(bW i₁).1, (bW i₂).1⟫_ℝ
        rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right hne, mul_zero, hbw]
    · have hne : (Fin.castLE (by omega) i₁ : Fin n) ≠ ⟨m - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hor := Submodule.inner_right_of_mem_orthogonal (bW i₁).2 hxW_orth
      change ⟪EuclideanSpace.single _ (1 : ℝ), EuclideanSpace.single _ (1 : ℝ)⟫_ℝ =
        ⟪(bW i₁).1, xW⟫_ℝ
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right hne, mul_zero, hor]
    · have hne : (⟨m - 1, by omega⟩ : Fin n) ≠ Fin.castLE (by omega) i₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hor := Submodule.inner_left_of_mem_orthogonal (bW i₂).2 hxW_orth
      change ⟪EuclideanSpace.single _ (1 : ℝ), EuclideanSpace.single _ (1 : ℝ)⟫_ℝ =
        ⟪xW, (bW i₂).1⟫_ℝ
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right hne, mul_zero, hor]
    · change ⟪EuclideanSpace.single _ (1 : ℝ), EuclideanSpace.single _ (1 : ℝ)⟫_ℝ = ⟪xW, xW⟫_ℝ
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_left rfl, mul_one,
        real_inner_self_eq_norm_sq, hxW_norm, one_pow, conj_trivial]
  obtain ⟨U, hU⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective n U
  have hQW : orthConjProj Q (stdCoordProj n (m - 1) (by omega)) = W := by
    have hrange : LinearMap.range
        (orthConjProj Q (stdCoordProj n (m - 1) (by omega))).1.toLinearMap = W_sub := by
      rw [range_orthConjProj, hQ]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        rintro _ ⟨x, rfl⟩
        have hx_sum : (stdCoordProj n (m - 1) (by omega)).1 x =
            ∑ i : Fin (m - 1), x.ofLp (Fin.castLE (by omega) i) •
              EuclideanSpace.single (Fin.castLE (by omega) i) (1 : ℝ) := by
          ext j
          rw [stdCoordProj_apply_ofLp]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, PiLp.single_apply]
          split_ifs with hj
          · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
            · simp
            · intro i _ hne
              have : j ≠ Fin.castLE (by omega) i := by
                intro h; apply hne; ext; simpa using (congrArg Fin.val h).symm
              simp [this]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : j ≠ Fin.castLE (by omega) i := by
              intro h; apply hj; rw [h]; exact i.2
            simp [hne]
        change U ((stdCoordProj n (m - 1) (by omega)).1 x) ∈ W_sub
        rw [hx_sum, map_sum]
        refine Submodule.sum_mem W_sub fun i _ ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem W_sub _ ?_
        have hi := hU (Sum.inl i)
        change U (EuclideanSpace.single (Fin.castLE (by omega) i) (1 : ℝ)) = (bW i).1 at hi
        rw [hi]; exact (bW i).2
      · rw [LinearEquiv.finrank_map_eq,
          finrank_range_of_mem_projectionGrassmannian (stdCoordProj n (m - 1) (by omega)).2,
          hW_fin]
    apply Subtype.ext
    rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian
        (orthConjProj Q (stdCoordProj n (m - 1) (by omega))).2,
      starProjection_congr_equiv hrange,
      starProjection_range_eq_self_of_mem_projectionGrassmannian W.2]
  refine ⟨Q, ?_⟩
  have hcanon : canonPlaneAt n m hm2 hmn s =
      planeFromPair (by omega) (stdCoordProj n (m - 1) (by omega)) _ :=
    dite_eq_left hP
  change orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn s) = planeFromPair (by omega) W e
  rw [hcanon]
  refine orthConjProj_liftOrth_planeFromPair_eq (by omega) Q
    (stdCoordProj n (m - 1) (by omega)) _ hQW e ?_
  dsimp only [canonSphere, canonVec]
  rw [orthToLinearIsometryEquiv_liftOrth_apply]
  simp only [map_add, map_smul, smul_eq_mul, spatialPart_spatialIncl, timePart_spatialIncl,
    spatialPart_verticalUnit, timePart_verticalUnit, smul_zero, add_zero, zero_add,
    mul_zero, mul_one]
  rw [hQ, show EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ) = v_fam (Sum.inr ())
      from rfl,
    hU (Sum.inr ()), show w_fam (Sum.inr ()) = xW from rfl, max_eq_right (sub_nonneg.mpr hP.2.le),
    max_eq_right hP.1.le, smul_smul, mul_inv_cancel₀ hsp_pos.ne', one_smul,
    ← htime_sq, ← htime, mkSpaceTime_spatialPart_timePart]

private lemma measure_eq_lintegral_canonPlaneAt {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (ν : Measure (Grass (n + 1) m)) [IsProbabilityMeasure ν]
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ν.map (orthConjProj (liftOrth Q)) = ν)
    (hIoo : ∀ᵐ P ∂ν, ‖P.1 (verticalUnit n)‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1)
    {E : Set (Grass (n + 1) m)} (hE : MeasurableSet E) :
    ν E = ∫⁻ s, (∫⁻ Q, E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)
        (orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn s))
        ∂(orthogonalHaarProbMeasure n))
      ∂(ν.map fun P ↦ ‖P.1 (verticalUnit n)‖ ^ 2) := by
  let γO := orthogonalHaarProbMeasure n
  let T : Grass (n + 1) m → ℝ := fun P ↦ ‖P.1 (verticalUnit n)‖ ^ 2
  have hT_cont : Continuous T :=
    ((isBoundedBilinearMap_apply.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).norm).pow 2
  let g : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ Q, E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)
      (orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn s)) ∂γO
  have hg_meas : Measurable g := by
    have hact_meas : Measurable fun p : ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
        E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)
          (orthConjProj (liftOrth p.2) (canonPlaneAt n m hm2 hmn p.1)) := by
      have h1 : Measurable fun p : ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
          orthConjProj (liftOrth p.2) (canonPlaneAt n m hm2 hmn p.1) :=
        (measurable_orthConjProj (n + 1) m).comp
          (((continuous_liftOrth n).measurable.comp measurable_snd).prodMk
            ((measurable_canonPlaneAt n m hm2 hmn).comp measurable_fst))
      exact (measurable_const.indicator hE).comp h1
    exact hact_meas.lintegral_prod_right'
  let F : Matrix.orthogonalGroup (Fin n) ℝ × Grass (n + 1) m → ℝ≥0∞ :=
    fun p ↦ E.indicator (1 : Grass (n + 1) m → ℝ≥0∞) (orthConjProj (liftOrth p.1) p.2)
  have hF_meas : Measurable F := (measurable_const.indicator hE).comp
    ((measurable_orthConjProj (n + 1) m).comp
      (((continuous_liftOrth n).measurable.comp measurable_fst).prodMk measurable_snd))
  have hLHS : ∫⁻ Q, ∫⁻ P, F (Q, P) ∂ν ∂γO = ν E := by
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∫⁻ P, F (Q, P) ∂ν = ν E := fun Q ↦ by
      change ∫⁻ P, (E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)) (orthConjProj (liftOrth Q) P) ∂ν = ν E
      rw [← lintegral_map (f := E.indicator (1 : Grass (n + 1) m → ℝ≥0∞))
        (measurable_const.indicator hE) (measurable_orthConjProj_right (liftOrth Q)),
        hinv Q, lintegral_indicator_one hE]
    simp_rw [hinner]
    simp [γO]
  have hRHS : ∫⁻ P, ∫⁻ Q, F (Q, P) ∂γO ∂ν = ∫⁻ s, g s ∂(ν.map T) := by
    have hae : (fun P ↦ ∫⁻ Q, F (Q, P) ∂γO) =ᵐ[ν] fun P ↦ g (T P) := by
      filter_upwards [hIoo] with P hP
      obtain ⟨R, hR⟩ := exists_orthConjProj_liftOrth_canonPlaneAt hm2 hmn hP
      change ∫⁻ Q, E.indicator (1 : Grass (n + 1) m → ℝ≥0∞) (orthConjProj (liftOrth Q) P) ∂γO =
        g (T P)
      conv_lhs =>
        rw [← hR]
      have hmul : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          orthConjProj (liftOrth Q)
              (orthConjProj (liftOrth R)
                (canonPlaneAt n m hm2 hmn (‖P.1 (verticalUnit n)‖ ^ 2))) =
            orthConjProj (liftOrth (Q * R))
              (canonPlaneAt n m hm2 hmn (‖P.1 (verticalUnit n)‖ ^ 2)) := fun Q ↦ by
        rw [← orthConjProj_mul, ← map_mul]
      simp_rw [hmul]
      exact lintegral_mul_right_eq_self
        (fun Q ↦ E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)
          (orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn (T P)))) R
    rw [lintegral_congr_ae hae, lintegral_map hg_meas hT_cont.measurable]
  have hfub := (lintegral_prod (μ := γO) (ν := ν) F hF_meas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γO) (ν := ν) F hF_meas.aemeasurable)
  rw [hLHS, hRHS] at hfub
  dsimp only [g, γO, T] at hfub
  exact hfub

private lemma measurable_betaPDF_local (a b : ℝ) : Measurable (betaPDF a b) := by
  have heq : betaPDF a b = fun x ↦ ENNReal.ofReal
      (if 0 < x ∧ x < 1 then (1 / beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1) else 0) :=
    funext fun x ↦ betaPDF_eq a b x
  rw [heq]
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · exact ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.sub measurable_id).pow_const _))

private lemma lintegral_betaMeasure_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(betaMeasure a b) = 0 ↔ ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g s = 0 := by
  have hpdf := measurable_betaPDF_local a b
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
    lintegral_withDensity_eq_lintegral_mul _ hpdf hg,
    lintegral_eq_zero_iff (hpdf.mul hg)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hpdf_pos : 0 < betaPDF a b s := by
      rw [betaPDF_of_pos_lt_one hsIoo.1 hsIoo.2, ENNReal.ofReal_pos]
      have hB := ProbabilityTheory.beta_pos ha hb
      have hx := Real.rpow_pos_of_pos hsIoo.1 (a - 1)
      have h1x := Real.rpow_pos_of_pos (sub_pos.mpr hsIoo.2) (b - 1)
      positivity
    have h0 : betaPDF a b s * g s = 0 := hs
    rcases mul_eq_zero.mp h0 with hpdf0 | hg0
    · exact False.elim (hpdf_pos.ne' hpdf0)
    · exact hg0
  · filter_upwards [h] with s hs
    change betaPDF a b s * g s = 0
    rw [hs, mul_zero]

/-- **Lemma 5.2**: For $2 \le m \le n$, the measures $\lambda_{n+1, m}$ and $\gamma_{n+1, m}$ on
$G(n + 1, m)$ are mutually absolutely continuous. -/
theorem bundleGrassmannianMeasure_eq_zero_iff {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {E : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)} (hE : MeasurableSet E) :
    bundleGrassmannianMeasure n m hm2 hmn E = 0 ↔
      grassmannianMeasure (n + 1) m (by omega) E = 0 := by
  let lamMeas := bundleGrassmannianMeasure n m hm2 hmn
  let gamMeas := grassmannianMeasure (n + 1) m (by omega)
  let T : Grass (n + 1) m → ℝ := fun P ↦ ‖P.1 (verticalUnit n)‖ ^ 2
  have hT_cont : Continuous T :=
    ((isBoundedBilinearMap_apply.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).norm).pow 2
  let g : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ Q, E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)
    (orthConjProj (liftOrth Q) (canonPlaneAt n m hm2 hmn s)) ∂(orthogonalHaarProbMeasure n)
  have hg_meas : Measurable g := by
    have h1 : Measurable fun p : ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
        orthConjProj (liftOrth p.2) (canonPlaneAt n m hm2 hmn p.1) :=
      (measurable_orthConjProj (n + 1) m).comp
        (((continuous_liftOrth n).measurable.comp measurable_snd).prodMk
          ((measurable_canonPlaneAt n m hm2 hmn).comp measurable_fst))
    exact ((measurable_const.indicator hE).comp h1).lintegral_prod_right'
  have hinv_lam : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      lamMeas.map (orthConjProj (liftOrth Q)) = lamMeas :=
    fun Q ↦ map_orthConjProj_liftOrth_bundleGrassmannianMeasure hm2 hmn Q
  have hinv_gam : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      gamMeas.map (orthConjProj (liftOrth Q)) = gamMeas :=
    fun Q ↦ (measurePreserving_orthConjProj (n + 1) m (by omega) (liftOrth Q)).map_eq
  have hIoo_lam : ∀ᵐ P ∂lamMeas, T P ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmap := ae_map_iff (μ := lamMeas) (f := T) (p := fun s : ℝ ↦ s ∈ Set.Ioo (0 : ℝ) 1)
      hT_cont.measurable.aemeasurable measurableSet_Ioo
    have hIoo : ∀ᵐ s ∂(lamMeas.map T), s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [map_norm_sq_verticalUnit_bundleGrassmannianMeasure hm2 hmn]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    exact hmap.mp hIoo
  have hIoo_gam : ∀ᵐ P ∂gamMeas, T P ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmap := ae_map_iff (μ := gamMeas) (f := T) (p := fun s : ℝ ↦ s ∈ Set.Ioo (0 : ℝ) 1)
      hT_cont.measurable.aemeasurable measurableSet_Ioo
    have hIoo : ∀ᵐ s ∂(gamMeas.map T), s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [map_norm_sq_verticalUnit_grassmannianMeasure (by omega) hmn]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    exact hmap.mp hIoo
  have hm_pos : 0 < (m : ℝ) / 2 := by
    have hm_pos' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hnm_pos : 0 < ((n + 1 - m : ℕ) : ℝ) / 2 := by
    have hnm' : (0 : ℝ) < (n + 1 - m : ℕ) := by exact_mod_cast (by omega : 0 < n + 1 - m)
    positivity
  have hlam_eq := measure_eq_lintegral_canonPlaneAt hm2 hmn lamMeas hinv_lam hIoo_lam hE
  have hgam_eq := measure_eq_lintegral_canonPlaneAt hm2 hmn gamMeas hinv_gam hIoo_gam hE
  rw [map_norm_sq_verticalUnit_bundleGrassmannianMeasure hm2 hmn] at hlam_eq
  rw [map_norm_sq_verticalUnit_grassmannianMeasure (by omega) hmn] at hgam_eq
  rw [hlam_eq, hgam_eq,
    lintegral_betaMeasure_eq_zero_iff (by norm_num) hnm_pos hg_meas,
    lintegral_betaMeasure_eq_zero_iff hm_pos hnm_pos hg_meas]

/-- Equivalence of almost-everywhere properties under $\lambda_{n+1, m}$ and $\gamma_{n+1, m}$
for $2 \le m \le n$. -/
theorem ae_bundleGrassmannianMeasure_iff {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {p : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m → Prop} :
    (∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn), p P) ↔
      ∀ᵐ P ∂(grassmannianMeasure (n + 1) m (by omega)), p P := by
  simp only [ae_iff]
  constructor
  · intro h0
    obtain ⟨E, hsub, hE, hE0⟩ := exists_measurable_superset_of_null h0
    exact measure_mono_null hsub ((bundleGrassmannianMeasure_eq_zero_iff hm2 hmn hE).mp hE0)
  · intro h0
    obtain ⟨E, hsub, hE, hE0⟩ := exists_measurable_superset_of_null h0
    exact measure_mono_null hsub ((bundleGrassmannianMeasure_eq_zero_iff hm2 hmn hE).mpr hE0)

end Papers.arxiv_2606_27191
