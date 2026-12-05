module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.GasperIntegral
public import Papers.arxiv_2606_29409.ThetaBasis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Generalized Theta-Space Gasper Contour Integral

Proves the generalized theta-space Gasper contour integral identity `\eqref{gcig}` for arbitrary
holomorphic $q$-quasi-periodic functions on $\mathbb{C} \setminus \{0\}$ over any
pole-separating contour cycle `C : TauCeti.Contour.Cycle`.

## Main declarations

* `Papers.arxiv_2606_29409.genGasperIntegral`: general-contour evaluation of `\eqref{gcig}`
  under `0 < ‖q‖ < 1`, balancing `∏ i, a i * b i = q`, non-coincidence `a 0 * (a 1)⁻¹ ∉ q ^ ℤ`,
  `SeparatesPoles q a b C`, holomorphy of `f` on `{0}ᶜ`, and `IsQuasiPeriodic q b f`.

## Source correspondence

Corresponds to Appendix A of `main.tex` (`arXiv:2606.29409v1`,
L346–359):

* Specialization of `\eqref{gcig}` to the six basis vectors `specMu q a b j k` via
  `gasperIntegral`: `genGasperIntegral_specMu`.
* Generic case via three-basis spanning (`ThetaBasis.isQuasiPeriodic_eq_linear_comb`):
  `genGasperIntegral_generic`.
* Removal of generic orbit-separation hypotheses via product-preserving continuous perturbation of
  `b`: `genGasperIntegral`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Filter Metric Set TauCeti TauCeti.Contour
open scoped Real Topology

/-! ### Specialization and generic theta-space theorem -/

private lemma genGasperIntegral_specMu {q : ℂ} {a b : Fin 3 → ℂ} {C : Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k)
    (hsep : SeparatesPoles q a b C)
    (j : Fin 3) (k : Fin 2) :
    contourIntegral C (genGasperIntegrand q a b (thetaBasisFn q (specMu q a b j k))) =
      genGasperRHS q a b (thetaBasisFn q (specMu q a b j k)) := by
  have hcongr :
      contourIntegral C (genGasperIntegrand q a b (thetaBasisFn q (specMu q a b j k))) =
        contourIntegral C (gasperIntegrand q (a ∘ permA k) (b ∘ permB j)) := by
    refine contourIntegral_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    exact genGasperIntegrand_specMu hq0 hq1 (hb0 j) hz0
      (hsep.qPochhammerInf_mul_ne_zero hq1 k.castSucc hz)
      (hsep.qPochhammerInf_div_ne_zero hq1 j hz)
  have hbal' : ∏ i : Fin 3, (a ∘ permA k) i * (b ∘ permB j) i = q := by
    simpa [Finset.prod_mul_distrib, Equiv.prod_comp (permA k) a,
      Equiv.prod_comp (permB j) b] using hbal
  have hgas := gasperIntegral hq0 hq1 hbal' ((hsep.comp_equiv (permA k) (permB j)).subTail)
  have hrhs := genGasperRHS_specMu hq0 hq1 ha0 hb0 hbal (qTheta_ne_zero hq1 ha01)
    (fun i l ↦ separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep i l) (j := j) (k := k)
  rw [hcongr, hgas, hrhs]

private lemma continuousOn_genGasperIntegrand {q : ℂ} (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} {C : Cycle} (hsep : SeparatesPoles q a b C)
    {g : ℂ → ℂ} (hg : ContinuousOn g (Cycle.trace C)) :
    ContinuousOn (genGasperIntegrand q a b g) (Cycle.trace C) := by
  have hz0 : ∀ z ∈ Cycle.trace C, z ≠ 0 := fun z hz h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
  have hPoch : ∀ {h : ℂ → ℂ}, ContinuousOn h (Cycle.trace C) →
      ContinuousOn (fun z ↦ qPochhammerInf (h z) q) (Cycle.trace C) := fun hh ↦
    (continuous_qPochhammerInf_left hq1).continuousOn.comp hh (fun _ _ ↦ mem_univ _)
  have hzinv : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Cycle.trace C) := continuousOn_id.inv₀ hz0
  have hden : ContinuousOn
      (fun z ↦ ∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q)
      (Cycle.trace C) := by
    refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
    exact (hPoch (continuousOn_id.mul continuousOn_const)).mul
      (hPoch (continuousOn_const.mul hzinv))
  have hden_ne : ∀ z ∈ Cycle.trace C,
      (∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q) ≠ 0 :=
    fun z hz ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hsep.qPochhammerInf_mul_ne_zero hq1 i hz)
        (hsep.qPochhammerInf_div_ne_zero hq1 i hz)
  have hfun : genGasperIntegrand q a b g = fun z ↦
      g z / ∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q :=
    funext (genGasperIntegrand_def q a b g)
  rw [hfun]
  exact hg.div hden hden_ne

private lemma genGasperIntegral_generic {q : ℂ} {a b : Fin 3 → ℂ} {f : ℂ → ℂ} {C : Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k)
    (ha0b0 : ∀ k : ℤ, a 0 * b 0 ≠ q ^ k)
    (ha1b0 : ∀ k : ℤ, a 1 * b 0 ≠ q ^ k)
    (hb01 : ∀ k : ℤ, b 0 * (b 1)⁻¹ ≠ q ^ k)
    (ha0b2 : ∀ k : ℤ, a 0 * b 2 ≠ q ^ k)
    (hprod : ∀ k : ℤ, q / (a 0 * a 1 * b 1 * b 2) ≠ q ^ k)
    (hsep : SeparatesPoles q a b C)
    (hf_an : AnalyticOnNhd ℂ f {0}ᶜ)
    (hf_qp : IsQuasiPeriodic q b f) :
    contourIntegral C (genGasperIntegrand q a b f) = genGasperRHS q a b f := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ i, b i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero])
  obtain ⟨c₀, c₁, c₂, hcomb⟩ := isQuasiPeriodic_eq_linear_comb hq0 hq1 ha0 hb0 ha01 ha0b0 ha1b0
    hb01 ha0b2 hprod hf_an hf_qp
  let φ₀ := thetaBasisFn q (specMu q a b 0 1)
  let φ₁ := thetaBasisFn q (specMu q a b 1 0)
  let φ₂ := thetaBasisFn q (specMu q a b 0 0)
  have htr_sub : Cycle.trace C ⊆ ({0}ᶜ : Set ℂ) := fun z hz h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
  have hI0 : ContinuousOn (genGasperIntegrand q a b φ₀) (Cycle.trace C) :=
    continuousOn_genGasperIntegrand hq1 hsep
      ((thetaBasisFn_analyticOnNhd hq1 _).continuousOn.mono htr_sub)
  have hI1 : ContinuousOn (genGasperIntegrand q a b φ₁) (Cycle.trace C) :=
    continuousOn_genGasperIntegrand hq1 hsep
      ((thetaBasisFn_analyticOnNhd hq1 _).continuousOn.mono htr_sub)
  have hI2 : ContinuousOn (genGasperIntegrand q a b φ₂) (Cycle.trace C) :=
    continuousOn_genGasperIntegrand hq1 hsep
      ((thetaBasisFn_analyticOnNhd hq1 _).continuousOn.mono htr_sub)
  have h01 : ContinuousOn
      (fun z ↦ c₀ * genGasperIntegrand q a b φ₀ z + c₁ * genGasperIntegrand q a b φ₁ z)
      (Cycle.trace C) :=
    (hI0.const_mul c₀).add (hI1.const_mul c₁)
  have hlhs_congr : contourIntegral C (genGasperIntegrand q a b f) =
      contourIntegral C (fun z ↦
        (c₀ * genGasperIntegrand q a b φ₀ z + c₁ * genGasperIntegrand q a b φ₁ z) +
          c₂ * genGasperIntegrand q a b φ₂ z) := by
    refine contourIntegral_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    simp only [genGasperIntegrand_def, hcomb z hz0]
    ring
  rw [hlhs_congr,
    contourIntegral_add hsep.zero_not_mem h01 (hI2.const_mul c₂),
    contourIntegral_add hsep.zero_not_mem (hI0.const_mul c₀) (hI1.const_mul c₁),
    contourIntegral_const_mul, contourIntegral_const_mul, contourIntegral_const_mul,
    genGasperIntegral_specMu hq0 hq1 ha0 hb0 hbal ha01 hsep 0 1,
    genGasperIntegral_specMu hq0 hq1 ha0 hb0 hbal ha01 hsep 1 0,
    genGasperIntegral_specMu hq0 hq1 ha0 hb0 hbal ha01 hsep 0 0]
  have hf0 := hcomb (a 0)⁻¹ (inv_ne_zero (ha0 0))
  have hf1 := hcomb (a 1)⁻¹ (inv_ne_zero (ha0 1))
  change c₀ * genGasperRHS q a b φ₀ + c₁ * genGasperRHS q a b φ₁ +
      c₂ * genGasperRHS q a b φ₂ = genGasperRHS q a b f
  simp only [genGasperRHS_def, hf0, hf1]
  ring

/-! ### Continuous perturbation and general theorem -/

private lemma finite_cube_eq (c : ℂ) : {t : ℂ | t ^ 3 = c}.Finite := by
  by_cases hne : ∃ t₀ : ℂ, t₀ ^ 3 = c
  · obtain ⟨t₀, rfl⟩ := hne
    let ω : ℂ := Complex.I * Real.sqrt 3
    let S : Finset ℂ := {t₀, (-1 + ω) / 2 * t₀, (-1 - ω) / 2 * t₀}
    refine S.finite_toSet.subset fun t ht ↦ ?_
    have hω : ω ^ 2 = -3 := by
      dsimp [ω]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hfac : (t - t₀) * (t - (-1 + ω) / 2 * t₀) * (t - (-1 - ω) / 2 * t₀) = 0 := by
      have h1 : (t - (-1 + ω) / 2 * t₀) * (t - (-1 - ω) / 2 * t₀) =
          t ^ 2 + t * t₀ + t₀ ^ 2 - (ω ^ 2 + 3) * t₀ ^ 2 / 4 := by ring
      rw [mul_assoc, h1, hω]
      have h2 : t ^ 3 - t₀ ^ 3 = 0 := sub_eq_zero.mpr ht
      linear_combination h2
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · have hemp : {t : ℂ | t ^ 3 = c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hne ⟨t, ht⟩
    rw [hemp]
    exact Set.finite_empty

private noncomputable def perturbB (b : Fin 3 → ℂ) (t : ℂ) : Fin 3 → ℂ :=
  ![t * b 0, t ^ 2 * b 1, (t⁻¹) ^ 3 * b 2]

private lemma perturbB_one (b : Fin 3 → ℂ) : perturbB b 1 = b := by
  ext i
  fin_cases i <;> simp [perturbB]

private lemma continuousAt_perturbB (b : Fin 3 → ℂ) (i : Fin 3) :
    ContinuousAt (fun t ↦ perturbB b t i) 1 := by
  fin_cases i
  · exact continuousAt_id.mul continuousAt_const
  · exact (continuousAt_id.pow 2).mul continuousAt_const
  · exact ((continuousAt_inv₀ one_ne_zero).pow 3).mul continuousAt_const

private lemma continuousAt_contourIntegral_genGasper_perturb {q : ℂ} (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} {f : ℂ → ℂ} {C : Cycle}
    (hsep : SeparatesPoles q a b C) (hf_an : AnalyticOnNhd ℂ f {0}ᶜ) :
    ContinuousAt (fun t ↦ contourIntegral C (genGasperIntegrand q a (perturbB b t) f)) 1 := by
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · have hconst : (fun t ↦ contourIntegral C (genGasperIntegrand q a (perturbB b t) f)) =
        fun _ ↦ 0 := by
      ext t
      rw [contourIntegral_def, Cycle.integral_eq_sum_support]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      exfalso
      have hmem : γ γ.a ∈ Cycle.trace C :=
        Cycle.mem_trace_iff.mpr ⟨γ, hγ, ⟨γ.a, left_mem_uIcc, rfl⟩⟩
      rw [hemp] at hmem
      exact hmem
    rw [hconst]
    exact continuousAt_const
  · let δ₀ : ℝ := 1 / 2
    have hδ₀ : 0 < δ₀ := by norm_num [δ₀]
    let K₀ : Set (ℂ × ℂ) := closedBall (1 : ℂ) δ₀ ×ˢ Cycle.trace C
    have hK₀ : IsCompact K₀ := (isCompact_closedBall (1 : ℂ) δ₀).prod (Cycle.isCompact_trace C)
    have htrace_ne0 : ∀ z ∈ Cycle.trace C, z ≠ 0 := fun z hz h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    have ht_ne0 : ∀ t ∈ closedBall (1 : ℂ) δ₀, t ≠ 0 := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm] at ht
      have hle := norm_sub_norm_le (1 : ℂ) t
      rw [norm_one, norm_sub_rev] at hle
      have hpos : δ₀ ≤ ‖t‖ := by dsimp [δ₀] at ht ⊢; linarith
      exact norm_pos_iff.mp (hδ₀.trans_le hpos)
    let Db : ℂ × ℂ → ℂ := fun p ↦ ∏ i : Fin 3, qPochhammerInf (perturbB b p.1 i * p.2⁻¹) q
    have hDb_cont : ContinuousOn Db K₀ := by
      have hPoch : ∀ {h : ℂ × ℂ → ℂ}, ContinuousOn h K₀ →
          ContinuousOn (fun p ↦ qPochhammerInf (h p) q) K₀ := fun hh ↦
        (continuous_qPochhammerInf_left hq1).continuousOn.comp hh (fun _ _ ↦ mem_univ _)
      have hzinv : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K₀ :=
        continuousOn_snd.inv₀ fun p (hp : p ∈ K₀) ↦ htrace_ne0 p.2 hp.2
      have hK₀_t : ∀ p ∈ K₀, p.1 ≠ 0 := fun p hp ↦ ht_ne0 p.1 hp.1
      have hb_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℂ × ℂ ↦ perturbB b p.1 i) K₀ := fun i ↦ by
        fin_cases i
        · exact continuousOn_fst.mul continuousOn_const
        · exact (continuousOn_fst.pow 2).mul continuousOn_const
        · exact ((continuousOn_fst.inv₀ hK₀_t).pow 3).mul continuousOn_const
      refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
      exact hPoch ((hb_cont i).mul hzinv)
    have hDb1_cont : ContinuousOn (fun z : ℂ ↦ ‖Db (1, z)‖) (Cycle.trace C) :=
      (hDb_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
        ⟨mem_closedBall_self hδ₀.le, hz⟩).norm
    obtain ⟨z_min, hz_min, hmin⟩ := (Cycle.isCompact_trace C).exists_isMinOn hne hDb1_cont
    let c₀ : ℝ := ‖Db (1, z_min)‖
    have hDb_ne1 : ∀ z ∈ Cycle.trace C, Db (1, z) ≠ 0 := fun z hz ↦ by
      dsimp [Db]
      rw [perturbB_one]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsep.qPochhammerInf_div_ne_zero hq1 i hz
    have hc₀ : 0 < c₀ := norm_pos_iff.mpr (hDb_ne1 z_min hz_min)
    have hDb_uc := hK₀.uniformContinuousOn_of_continuous hDb_cont
    rw [Metric.uniformContinuousOn_iff] at hDb_uc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hDb_uc (c₀ / 2) (half_pos hc₀)
    let δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    have hDb_ne : ∀ p ∈ closedBall (1 : ℂ) δ ×ˢ Cycle.trace C, Db p ≠ 0 :=
        fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ by
      have ht₀ : t ∈ closedBall (1 : ℂ) δ₀ := closedBall_subset_closedBall (min_le_left _ _) ht
      have hdist : dist (t, z) (1, z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hlt : dist t 1 ≤ δ := mem_closedBall.mp ht
        linarith [min_le_right δ₀ (δ₁ / 2)]
      have hclose := hδ₁_spec (t, z) ⟨ht₀, hz⟩ (1, z) ⟨mem_closedBall_self hδ₀.le, hz⟩ hdist
      rw [dist_eq_norm, norm_sub_rev] at hclose
      have hge : c₀ ≤ ‖Db (1, z)‖ := hmin hz
      have htri := norm_sub_norm_le (Db (1, z)) (Db (t, z))
      exact norm_pos_iff.mp ((half_pos hc₀).trans (by linarith))
    let K : Set (ℂ × ℂ) := closedBall (1 : ℂ) δ ×ˢ Cycle.trace C
    have hK : IsCompact K := (isCompact_closedBall (1 : ℂ) δ).prod (Cycle.isCompact_trace C)
    have hK_sub : K ⊆ K₀ :=
      Set.prod_mono (closedBall_subset_closedBall (min_le_left _ _)) Subset.rfl
    let G : ℂ → ℂ → ℂ := fun t z ↦
      (2 * Real.pi * Complex.I * z)⁻¹ * genGasperIntegrand q a (perturbB b t) f z
    have hG_cont : ContinuousOn (Function.uncurry G) K := by
      have hPoch : ∀ {h : ℂ × ℂ → ℂ}, ContinuousOn h K →
          ContinuousOn (fun p ↦ qPochhammerInf (h p) q) K := fun hh ↦
        (continuous_qPochhammerInf_left hq1).continuousOn.comp hh (fun _ _ ↦ mem_univ _)
      have htwo : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hK_z : ∀ p ∈ K, p.2 ≠ 0 := fun p hp ↦ htrace_ne0 p.2 hp.2
      have hpre : ContinuousOn (fun p : ℂ × ℂ ↦ (2 * Real.pi * Complex.I * p.2)⁻¹) K :=
        (continuousOn_const.mul continuousOn_snd).inv₀ fun p hp ↦
          mul_ne_zero htwo (hK_z p hp)
      have hf_cont : ContinuousOn (fun p : ℂ × ℂ ↦ f p.2) K :=
        hf_an.continuousOn.comp continuousOn_snd fun p hp h0 ↦ hK_z p hp h0
      have hDa_cont : ContinuousOn
          (fun p : ℂ × ℂ ↦ ∏ i : Fin 3, qPochhammerInf (p.2 * a i) q) K :=
        continuousOn_finsetProd Finset.univ fun i _ ↦
          hPoch (continuousOn_snd.mul continuousOn_const)
      have hDa_ne : ∀ p ∈ K, (∏ i : Fin 3, qPochhammerInf (p.2 * a i) q) ≠ 0 := fun p hp ↦
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsep.qPochhammerInf_mul_ne_zero hq1 i hp.2
      have hfun : Function.uncurry G = fun p : ℂ × ℂ ↦
          (2 * Real.pi * Complex.I * p.2)⁻¹ *
            (f p.2 / ((∏ i : Fin 3, qPochhammerInf (p.2 * a i) q) * Db p)) := by
        ext ⟨t, z⟩
        dsimp [G, Db]
        rw [genGasperIntegrand_def, Finset.prod_mul_distrib]
      rw [hfun]
      exact hpre.mul (hf_cont.div (hDa_cont.mul (hDb_cont.mono hK_sub))
        fun p hp ↦ mul_ne_zero (hDa_ne p hp) (hDb_ne p hp))
    have hG_uc := hK.uniformContinuousOn_of_continuous hG_cont
    rw [Metric.uniformContinuousOn_iff] at hG_uc
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L_C : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
      |(FreeAbelianGroup.coeff γ C : ℝ)| *
        ∫ t in Set.uIoc γ.a γ.b, ‖deriv (Function.extend Subtype.val γ.toFun 0) t‖
    have hL_nn : 0 ≤ L_C := Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    have hL_pos : 0 < L_C + 1 := by linarith
    obtain ⟨η₁, hη₁, hη₁_spec⟩ := hG_uc (ε / (L_C + 1)) (div_pos hε hL_pos)
    refine ⟨min δ η₁, lt_min hδ hη₁, fun {t} ht ↦ ?_⟩
    have ht_cb : t ∈ closedBall (1 : ℂ) δ := mem_closedBall.mpr (ht.le.trans (min_le_left _ _))
    have hbound : ∀ z ∈ Cycle.trace C, ‖G t z - G 1 z‖ ≤ ε / (L_C + 1) := by
      intro z hz
      have hdist : dist (t, z) (1, z) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact ht.trans_le (min_le_right _ _)
      have hclose := hη₁_spec (t, z) ⟨ht_cb, hz⟩ (1, z) ⟨mem_closedBall_self hδ.le, hz⟩ hdist
      rw [dist_eq_norm] at hclose
      exact hclose.le
    rw [dist_eq_norm, contourIntegral_def, contourIntegral_def]
    change ‖Cycle.integral (G t) C - Cycle.integral (G 1) C‖ < ε
    have hf_cont : ContinuousOn (G t) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht_cb, hz⟩
    have hg_cont : ContinuousOn (G 1) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
        ⟨mem_closedBall_self hδ.le, hz⟩
    rw [← Cycle.integral_sub hf_cont hg_cont]
    refine (Cycle.norm_integral_le_of_norm_le_const hbound).trans_lt ?_
    calc L_C * (ε / (L_C + 1)) < (L_C + 1) * (ε / (L_C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L_C) (div_pos hε hL_pos)
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma continuousAt_genGasperRHS_perturb {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k)
    {f : ℂ → ℂ} {C : Cycle} (hsep : SeparatesPoles q a b C) :
    ContinuousAt (fun t ↦ genGasperRHS q a (perturbB b t) f) 1 := by
  have hqTheta_cont : ∀ i j : Fin 3,
      ContinuousAt (fun t ↦ qTheta q (a i * perturbB b t j)) 1 := by
    intro i j
    have hne : a i * perturbB b 1 j ≠ 0 := by
      rw [perturbB_one]
      exact mul_ne_zero (ha0 i) (hb0 j)
    exact ((differentiableOn_qTheta hq1).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hne)).comp (f := fun t ↦ a i * perturbB b t j)
      ((continuousAt_perturbB b j).const_mul (a i))
  have hPoch_cont : ∀ i j : Fin 3,
      ContinuousAt (fun t ↦ qPochhammerInf (a i * perturbB b t j) q) 1 := fun i j ↦
    (continuous_qPochhammerInf_left hq1).continuousAt.comp (f := fun t ↦ a i * perturbB b t j)
      ((continuousAt_perturbB b j).const_mul (a i))
  have hqTheta_prod : ∀ i : Fin 3,
      ContinuousAt (fun t ↦ ∏ j : Fin 3, qTheta q (a i * perturbB b t j)) 1 := fun i ↦
    tendsto_finsetProd Finset.univ fun j _ ↦ (hqTheta_cont i j).tendsto
  have hnum_cont : ContinuousAt (fun t ↦
      a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * perturbB b t i)) -
        a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * perturbB b t i))) 1 :=
    ((hqTheta_prod 0).const_mul (a 1 * f (a 1)⁻¹)).sub
      ((hqTheta_prod 1).const_mul (a 0 * f (a 0)⁻¹))
  have hPoch_prod : ContinuousAt (fun t ↦
      ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * perturbB b t j) q) 1 :=
    tendsto_finsetProd Finset.univ fun i _ ↦
      tendsto_finsetProd Finset.univ fun j _ ↦ (hPoch_cont i j).tendsto
  have hden_cont : ContinuousAt (fun t ↦
      qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
        ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * perturbB b t j) q) 1 :=
    hPoch_prod.const_mul (qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹))
  have hden_ne : qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
      ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * perturbB b 1 j) q ≠ 0 := by
    rw [perturbB_one]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1) (ha0 1)) (qTheta_ne_zero hq1 ha01)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep i j
  have hfun : (fun t ↦ genGasperRHS q a (perturbB b t) f) = fun t ↦
      (a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * perturbB b t i)) -
        a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * perturbB b t i))) /
      (qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
        ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * perturbB b t j) q) :=
    funext fun t ↦ genGasperRHS_def q a (perturbB b t) f
  rw [hfun]
  exact hnum_cont.div hden_cont hden_ne

/-- General-contour evaluation of the theta-space Gasper integral `\eqref{gcig}` for any
holomorphic $q$-quasi-periodic function $f$ on $\mathbb{C} \setminus \{0\}$. -/
theorem genGasperIntegral {q : ℂ} {a b : Fin 3 → ℂ} {f : ℂ → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k)
    (hsep : SeparatesPoles q a b C)
    (hf_an : AnalyticOnNhd ℂ f {0}ᶜ)
    (hf_qp : IsQuasiPeriodic q b f) :
    contourIntegral C (genGasperIntegrand q a b f) = genGasperRHS q a b f := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ i, b i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero])
  have hcont_LHS := continuousAt_contourIntegral_genGasper_perturb hq1 hsep hf_an
  have hcont_RHS := continuousAt_genGasperRHS_perturb hq0 hq1 ha0 hb0 ha01 (f := f) hsep
  have hsep_ev : ∀ᶠ t in 𝓝 (1 : ℂ), SeparatesPoles q a (perturbB b t) C :=
    separatesPoles_eventually hq0 hq1 hsep ha0 continuousAt_const
      (continuousAt_pi.mpr (continuousAt_perturbB b)) rfl (perturbB_one b)
  have hne0_ev : ∀ᶠ t in 𝓝 (1 : ℂ), t ≠ 0 := isOpen_compl_singleton.eventually_mem one_ne_zero
  let S₁ : Set ℂ := Set.range fun k : ℤ ↦ q ^ k * (a 0 * b 0)⁻¹
  let S₂ : Set ℂ := Set.range fun k : ℤ ↦ q ^ k * (a 1 * b 0)⁻¹
  let S₃ : Set ℂ := Set.range fun k : ℤ ↦ b 0 * (b 1)⁻¹ * q ^ (-k)
  let S₄ : Set ℂ := ⋃ k : ℤ, {t : ℂ | t ^ 3 = a 0 * b 2 * q ^ (-k)}
  let S₅ : Set ℂ := Set.range fun k : ℤ ↦ q ^ k * (a 2 * b 0)⁻¹
  let S : Set ℂ := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅
  have hS : S.Countable := by
    have hS4 : S₄.Countable := Set.countable_iUnion fun k ↦ (finite_cube_eq _).countable
    exact ((((Set.countable_range _).union (Set.countable_range _)).union
      (Set.countable_range _)).union hS4).union (Set.countable_range _)
  have hbal' : a 0 * a 1 * a 2 * b 0 * b 1 * b 2 = q := by
    rw [Fin.prod_univ_three] at hbal
    linear_combination hbal
  have hfreq : ∃ᶠ t in 𝓝 (1 : ℂ),
      contourIntegral C (genGasperIntegrand q a (perturbB b t) f) =
        genGasperRHS q a (perturbB b t) f := by
    rw [Filter.frequently_iff]
    intro T hT
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hT (hsep_ev.and hne0_ev))
    obtain ⟨t, ht_compl, ht_ball⟩ :=
      (hS.dense_compl ℂ).exists_mem_open isOpen_ball ⟨1, mem_ball_self hδ⟩
    obtain ⟨ht_T, ht_sep, ht_ne0⟩ := hδ_sub ht_ball
    refine ⟨t, ht_T, ?_⟩
    have hbal_t : ∏ i : Fin 3, a i * perturbB b t i = q := by
      rw [← hbal, Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp [perturbB]
      field_simp [ht_ne0]
    have hqp_t : IsQuasiPeriodic q (perturbB b t) f := by
      rw [isQuasiPeriodic_def] at hf_qp ⊢
      intro z hz
      rw [hf_qp z hz]
      congr 2
      dsimp [perturbB]
      field_simp [ht_ne0]
    have ha0b0_t : ∀ k : ℤ, a 0 * perturbB b t 0 ≠ q ^ k := fun k hk ↦
      ht_compl (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, by
        change a 0 * (t * b 0) = q ^ k at hk
        dsimp only
        rw [← hk]
        field_simp [ha0 0, hb0 0]⟩))))
    have ha1b0_t : ∀ k : ℤ, a 1 * perturbB b t 0 ≠ q ^ k := fun k hk ↦
      ht_compl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by
        change a 1 * (t * b 0) = q ^ k at hk
        dsimp only
        rw [← hk]
        field_simp [ha0 1, hb0 0]⟩))))
    have hb01_t : ∀ k : ℤ, perturbB b t 0 * (perturbB b t 1)⁻¹ ≠ q ^ k := fun k hk ↦
      ht_compl (Or.inl (Or.inl (Or.inr ⟨k, by
        change (t * b 0) * (t ^ 2 * b 1)⁻¹ = q ^ k at hk
        dsimp only
        rw [zpow_neg, ← hk]
        field_simp [ht_ne0, hb0 0, hb0 1]⟩)))
    have ha0b2_t : ∀ k : ℤ, a 0 * perturbB b t 2 ≠ q ^ k := fun k hk ↦
      ht_compl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, by
        change a 0 * ((t⁻¹) ^ 3 * b 2) = q ^ k at hk
        change t ^ 3 = a 0 * b 2 * q ^ (-k)
        rw [zpow_neg, ← hk]
        field_simp [ht_ne0, ha0 0, hb0 2]⟩)))
    have hprod_t : ∀ k : ℤ,
        q / (a 0 * a 1 * perturbB b t 1 * perturbB b t 2) ≠ q ^ k := fun k hk ↦
      ht_compl (Or.inr ⟨k, by
        change q / (a 0 * a 1 * (t ^ 2 * b 1) * ((t⁻¹) ^ 3 * b 2)) = q ^ k at hk
        dsimp only
        rw [← hk, ← hbal']
        field_simp [ht_ne0, ha0 0, ha0 1, ha0 2, hb0 0, hb0 1, hb0 2]⟩)
    exact genGasperIntegral_generic hq0 hq1 hbal_t ha01 ha0b0_t ha1b0_t hb01_t ha0b2_t hprod_t
      ht_sep hf_an hqp_t
  simpa [perturbB_one] using
    tendsto_nhds_unique_of_frequently_eq hcont_LHS.tendsto hcont_RHS.tendsto hfreq

end Papers.arxiv_2606_29409
