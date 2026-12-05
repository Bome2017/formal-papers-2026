module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.DDEEquivalence
import Papers.arxiv_2605_16631.TransportPDE

/-!
# DDE–PIE Converse Reconstruction and Stability Transfer

Converse direction of the DDE–PIE equivalence (Lemma 3), reconstructing
a multi-delay DDE trajectory and Sobolev initial history from any PIE solution via the
1D transport method of characteristics (`TransportPDE.lean`), together with the exponential
stability transfer from PIEs to DDEs (Lemma 6) for Braghini,
Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.pieChannelFun`: reconstructed spatial delay channel
  $\phi_i(t, s) = x(t) - \int_s^0 \mathbf{x}_{2,i}(t, \theta)\,d\theta$ from a PIE state.
- `pie_to_dde_sol`: converse direction of Lemma 3, reconstructing an `IsDDESol` from any
  compatible `IsPIESol`.
- `Papers.arxiv_2605_16631.pie_exp_stable_implies_dde`: exponential stability of the PIE
  with decay rate $\alpha > 0$ implies exponential stability of the DDE with decay rate
  $\alpha > 0$ (Lemma 6).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{LemPIEDDE}` (Lemma 3, converse direction) and
  `\label{thmstability}` (Lemma 6).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial Topology

public section

/-! ### Channel Reconstruction Function -/

/-- Delay channel function $\phi_i(t, s) = x(t) - \int_s^0 \mathbf{x}_{2, i}(t, \theta)\,d\theta$
reconstructed from a PIE state $\mathbf{x}(t) = (x(t), \mathbf{x}_2(t)) \in \mathbb{R}L_2^{m, mK}$
for $s \in [-1, 0]$ and delay channel $i \in \mathrm{Fin}\,K$. -/
@[expose] noncomputable def pieChannelFun {K m : ℕ} (v : RL2 m (m * K)) (i : Fin K) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m =>
    v.ofLp.1.ofLp j -
      ∫ θ in s..(0 : ℝ),
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, i))

/-- Unfolding lemma for `pieChannelFun`. -/
theorem pieChannelFun_def {K m : ℕ} (v : RL2 m (m * K)) (i : Fin K) (s : ℝ) :
    pieChannelFun v i s = WithLp.toLp 2 fun j : Fin m =>
      v.ofLp.1.ofLp j -
        ∫ θ in s..(0 : ℝ),
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, i)) :=
  rfl

/-- Coordinatewise evaluation of `pieChannelFun`. -/
@[simp]
theorem pieChannelFun_apply {K m : ℕ} (v : RL2 m (m * K)) (i : Fin K) (s : ℝ) (j : Fin m) :
    (pieChannelFun v i s).ofLp j =
      v.ofLp.1.ofLp j -
        ∫ θ in s..(0 : ℝ),
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, i)) :=
  rfl

/-- At the boundary $s = 0$, every channel matches the lumped state $x(t)$. -/
@[simp]
theorem pieChannelFun_zero {K m : ℕ} (v : RL2 m (m * K)) (i : Fin K) :
    pieChannelFun v i 0 = v.ofLp.1 := by
  ext j
  simp

end

/-! ### Private Helpers for PIE-to-DDE Reconstruction -/

private lemma pieT_fst_eq {K m : ℕ} (v : RL2 m (m * K)) :
    (pieT K m v).ofLp.1 = v.ofLp.1 := by
  ext i
  rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def]
  simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
    MeasureTheory.integral_zero, add_zero]
  change (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j * v.ofLp.1.ofLp j) = v.ofLp.1.ofLp i
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

private lemma pieT_snd_coord_ae {K m : ℕ} (v : RL2 m (m * K)) (j : Fin m) (i : Fin K) :
    ∀ᵐ s ∂unitMeasure,
      ((pieT K m v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s (finProdFinEquiv (j, i)) =
      (pieChannelFun v i s).ofLp j := by
  let idx := finProdFinEquiv (j, i)
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams K m) v,
    ae_restrict_mem measurableSet_Icc] with s hs hsIcc
  change ((pieTParams K m).toCLM v).ofLp.2 s idx = _
  rw [hs]
  simp only [pieTParams_def, Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
    evalPoly2_zero, MeasureTheory.integral_zero, add_zero]
  have hQ2_pt : ∀ k : Fin m,
      Polynomial.eval s (if (finProdFinEquiv.symm idx).1 = k then (1 : Polynomial ℝ) else 0) =
        if j = k then (1 : ℝ) else 0 := fun k => by
    have hsymm : (finProdFinEquiv.symm idx).1 = j := by simp [idx]
    rw [hsymm]
    split_ifs <;> simp
  have hQ2 : (∑ k : Fin m,
      Polynomial.eval s (if (finProdFinEquiv.symm idx).1 = k then (1 : Polynomial ℝ) else 0) *
        v.ofLp.1.ofLp k) = v.ofLp.1.ofLp j := by
    simp_rw [hQ2_pt]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Ne.symm hkj])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    simp
  have hR2 : (∑ idx₂ : Fin (m * K), ∫ θ in Set.Ioc s 0,
      evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
      -(∫ θ in s..(0 : ℝ), (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) := by
    have hR2_pt : ∀ idx₂ : Fin (m * K), ∀ θ : ℝ,
        evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ =
          if idx = idx₂ then (-1 : ℝ) else 0 := fun idx₂ θ => by
      split_ifs
      · change ((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C s)).eval θ = -1
        simp
      · exact evalPoly2_zero s θ
    have hterm : ∀ idx₂ : Fin (m * K),
        (∫ θ in Set.Ioc s 0,
          evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
        ∫ θ in Set.Ioc s 0, (if idx = idx₂ then (-1 : ℝ) else 0) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂ := fun idx₂ =>
      integral_congr_ae (ae_of_all _ fun θ => by dsimp only; rw [hR2_pt idx₂ θ])
    simp_rw [hterm]
    rw [Finset.sum_eq_single idx (fun idx₂ _ hne => by simp [Ne.symm hne])
      (fun hi => absurd (Finset.mem_univ idx) hi)]
    simp only [ite_true, neg_one_mul, integral_neg, intervalIntegral.integral_of_le hsIcc.2]
  change (∑ k : Fin m,
      Polynomial.eval s (if (finProdFinEquiv.symm idx).1 = k then (1 : Polynomial ℝ) else 0) *
        v.ofLp.1.ofLp k) +
    (∑ idx₂ : Fin (m * K), ∫ θ in Set.Ioc s 0,
      evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
    v.ofLp.1.ofLp j - ∫ θ in s..(0 : ℝ), (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx
  rw [hQ2, hR2, sub_eq_add_neg]

private noncomputable def coordScalCLM {d : ℕ} (idx : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj idx).comp
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordScalCLM_apply {d : ℕ} (idx : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordScalCLM idx x = x.ofLp idx := rfl

private noncomputable def pieCoordLpCLM {m K : ℕ} (idx : Fin (m * K)) :
    RL2 m (m * K) →L[ℝ] MeasureTheory.Lp ℝ 2 unitMeasure :=
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  (ContinuousLinearMap.compLpL 2 unitMeasure (coordScalCLM idx)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (L2Vec (m * K))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (L2Vec (m * K))).toContinuousLinearMap)

private lemma pieCoordLpCLM_ae {m K : ℕ} (idx : Fin (m * K)) (v : RL2 m (m * K)) :
    (pieCoordLpCLM idx v : ℝ → ℝ) =ᵐ[unitMeasure] fun s =>
      (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := unitMeasure) (coordScalCLM idx) v.ofLp.2

private lemma pieCoordLpCLM_pieA_add_pieB {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (τ : Fin K → ℝ)
    (v : RL2 m (m * K)) (u0 : EuclideanSpace ℝ (Fin n_u)) (j : Fin m) (i : Fin K) :
    pieCoordLpCLM (finProdFinEquiv (j, i)) (pieA A Aᵢ τ v + pieB K B u0) =
      (τ i)⁻¹ • pieCoordLpCLM (finProdFinEquiv (j, i)) v := by
  let idx := finProdFinEquiv (j, i)
  rw [Lp.ext_iff]
  have hsum : (pieA A Aᵢ τ v + pieB K B u0).ofLp.2 =
      (pieA A Aᵢ τ v).ofLp.2 + (pieB K B u0).ofLp.2 := rfl
  have h1 := pieCoordLpCLM_ae idx (pieA A Aᵢ τ v + pieB K B u0)
  have h2 := pieCoordLpCLM_ae idx v
  filter_upwards [h1, h2, Lp.coeFn_smul (τ i)⁻¹ (pieCoordLpCLM idx v),
    Lp.coeFn_add (pieA A Aᵢ τ v).ofLp.2 (pieB K B u0).ofLp.2,
    FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) v,
    FourPIParams.toCLM_apply_snd_ae (pieBParams K B) _] with
    s hs1 hs2 hsm hsadd hsa hsb
  rw [hs1, hsm, Pi.smul_apply, smul_eq_mul, hs2, hsum, hsadd, Pi.add_apply]
  change (((pieAParams A Aᵢ τ).toCLM v).ofLp.2 s).ofLp idx +
      (((pieBParams K B).toCLM _).ofLp.2 s).ofLp idx =
    (τ i)⁻¹ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx
  rw [hsa, hsb]
  simp only [pieAParams_def, pieBParams_def, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    Finset.sum_const_zero, evalPoly2_zero, MeasureTheory.integral_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single idx (fun idx₂ _ hne => by simp [Ne.symm hne])
    (fun hi => absurd (Finset.mem_univ idx) hi)]
  have hsymm : (finProdFinEquiv.symm idx).2 = i := by simp [idx]
  rw [hsymm]
  simp

private lemma integrable_bot_coord {m K : ℕ} (v : RL2 m (m * K)) (idx : Fin (m * K)) :
    IntegrableOn (fun θ => (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx)
      (Set.Icc (-1 : ℝ) 0) volume := by
  have hm : MemLp (fun θ => (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) 2 unitMeasure :=
    (Lp.memLp (pieCoordLpCLM idx v)).ae_eq (pieCoordLpCLM_ae idx v)
  exact hm.integrable one_le_two

private lemma continuousOn_memLp_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f 2 (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

private lemma pie_fst_continuousOn {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ)
    (x_pie : ℝ → RL2 m (m * K)) (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsPIESol (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ) x_pie u y) :
    ContinuousOn (fun r => (x_pie r).ofLp.1) (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  let T_end : ℝ := t + 1
  have hTend : 0 ≤ T_end := by linarith
  let fstCLM : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (L2Vec (m * K))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (L2Vec (m * K))).toContinuousLinearMap
  let g : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun r => fstCLM (pieA A Aᵢ τ (x_pie r) + pieB K B (u r))
  have hg_mem : MemLp g 2 (volume.restrict (Set.Icc 0 T_end)) :=
    fstCLM.comp_memLp' (hsol.1 T_end hTend)
  have hg_int : IntegrableOn g (Set.uIcc 0 T_end) volume := by
    rw [Set.uIcc_of_le hTend]
    exact hg_mem.integrable one_le_two
  have hprim : ContinuousOn (fun r => ∫ q in (0 : ℝ)..r, g q) (Set.Icc 0 T_end) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval hg_int
    rwa [Set.uIcc_of_le hTend] at h1
  have heq : Set.EqOn (fun r => (x_pie r).ofLp.1)
      (fun r => (x_pie 0).ofLp.1 + ∫ q in (0 : ℝ)..r, g q) (Set.Icc 0 T_end) := by
    intro r hr
    dsimp only
    have hr_int : IntervalIntegrable (fun q => pieA A Aᵢ τ (x_pie q) + pieB K B (u q))
        volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1]
      exact ((hsol.1 r hr.1).integrable one_le_two).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hcomm := fstCLM.intervalIntegral_comp_comm hr_int
    change (∫ q in (0 : ℝ)..r, g q) =
      fstCLM (∫ q in (0 : ℝ)..r, (pieA A Aᵢ τ (x_pie q) + pieB K B (u q))) at hcomm
    rw [hcomm, hsol.2.1 0 r le_rfl hr.1, map_sub]
    change (x_pie r).ofLp.1 = (x_pie 0).ofLp.1 +
      ((pieT K m (x_pie r)).ofLp.1 - (pieT K m (x_pie 0)).ofLp.1)
    rw [pieT_fst_eq, pieT_fst_eq]
    abel
  have hcont_icc : ContinuousOn (fun r => (x_pie r).ofLp.1) (Set.Icc 0 T_end) :=
    (continuousOn_const.add hprim).congr heq
  have hmem : Set.Icc 0 T_end ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T_end, isOpen_Iio, by simp [T_end],
      fun q ⟨hq1, hq2⟩ => ⟨hq2, hq1.le⟩⟩
  exact (hcont_icc t ⟨ht0, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

private lemma piesol_channel_transport {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (hτ_pos : ∀ i, 0 < τ i)
    (x_pie : ℝ → RL2 m (m * K)) (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsPIESol (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ) x_pie u y)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin K) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (0 ≤ t + s * τ i → pieChannelFun (x_pie t) i s = (x_pie (t + s * τ i)).ofLp.1) ∧
    (t + s * τ i ≤ 0 → pieChannelFun (x_pie t) i s = pieChannelFun (x_pie 0) i (s + t / τ i)) := by
  have hx_cont : ContinuousOn (fun r => (x_pie r).ofLp.1) (Set.Ici 0) :=
    pie_fst_continuousOn A Aᵢ B C Cᵢ τ x_pie u y hsol
  have hcoord : ∀ j : Fin m,
      (0 ≤ t + s * τ i →
        (pieChannelFun (x_pie t) i s).ofLp j = (x_pie (t + s * τ i)).ofLp.1.ofLp j) ∧
      (t + s * τ i ≤ 0 →
        (pieChannelFun (x_pie t) i s).ofLp j =
          (pieChannelFun (x_pie 0) i (s + t / τ i)).ofLp j) := by
    intro j
    let idx := finProdFinEquiv (j, i)
    let xj : ℝ → ℝ := fun r => (x_pie r).ofLp.1.ofLp j
    have hxj_cont : ContinuousOn xj (Set.Ici 0) :=
      (coordScalCLM j).continuous.comp_continuousOn hx_cont
    let f : ℝ → MeasureTheory.Lp ℝ 2 unitMeasure := fun r => pieCoordLpCLM idx (x_pie r)
    let φ_Lp : ℝ → MeasureTheory.Lp ℝ 2 unitMeasure :=
      fun r => pieCoordLpCLM idx (pieT K m (x_pie r))
    have hφ : ∀ r : ℝ, 0 ≤ r →
        φ_Lp r =ᵐ[unitMeasure] fun s' => xj r - ∫ θ in s'..(0 : ℝ), (f r : ℝ → ℝ) θ := by
      intro r _
      filter_upwards [pieCoordLpCLM_ae idx (pieT K m (x_pie r)),
        pieT_snd_coord_ae (x_pie r) j i, ae_restrict_mem measurableSet_Icc] with s' hs1 hs2 hsIcc
      rw [hs1, hs2]
      dsimp only [pieChannelFun_apply, xj]
      congr 1
      have hsub : Set.uIoc s' 0 ⊆ Set.Icc (-1 : ℝ) 0 := by
        rw [Set.uIoc_of_le hsIcc.2]
        exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hsIcc.1)
      have hae0 : ∀ᵐ θ ∂volume.restrict (Set.Icc (-1 : ℝ) 0),
          ((pieCoordLpCLM idx (x_pie r) : MeasureTheory.Lp ℝ 2 unitMeasure) : ℝ → ℝ) θ =
            ((x_pie r).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx :=
        pieCoordLpCLM_ae idx (x_pie r)
      have hae_vol := (ae_restrict_iff' measurableSet_Icc).mp hae0
      refine (intervalIntegral.integral_congr_ae ?_).symm
      filter_upwards [hae_vol] with θ hθ hθ_u
      exact hθ (hsub hθ_u)
    have hf_mem : ∀ T_end : ℝ, 0 ≤ T_end → MemLp f 2 (volume.restrict (Set.Icc 0 T_end)) := by
      intro T_end hTend
      have hg_lp : MemLp (fun r => pieCoordLpCLM idx (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)))
          2 (volume.restrict (Set.Icc 0 T_end)) :=
        (pieCoordLpCLM idx).comp_memLp' (hsol.1 T_end hTend)
      have hfn : f = fun r => (τ i) •
          pieCoordLpCLM idx (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)) := by
        ext1 r
        change pieCoordLpCLM idx (x_pie r) = _
        rw [pieCoordLpCLM_pieA_add_pieB A Aᵢ B τ (x_pie r) (u r) j i,
          smul_inv_smul₀ (hτ_pos i).ne']
      rw [hfn]
      exact hg_lp.const_smul (τ i)
    have hflp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ r in a..b, (τ i)⁻¹ • f r = φ_Lp b - φ_Lp a := by
      intro a b ha hab
      have hb : 0 ≤ b := le_trans ha hab
      have hg_int : IntervalIntegrable (fun r => pieA A Aᵢ τ (x_pie r) + pieB K B (u r))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact ((hsol.1 b hb).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha))
            le_rfl)
      have hcomm := (pieCoordLpCLM idx).intervalIntegral_comp_comm hg_int
      have hcongr : (fun r => (τ i)⁻¹ • f r) =
          fun r => pieCoordLpCLM idx (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)) := by
        ext1 r
        exact (pieCoordLpCLM_pieA_add_pieB A Aᵢ B τ (x_pie r) (u r) j i).symm
      rw [hcongr, hcomm, hsol.2.1 a b ha hab, map_sub]
    have hchar := transport_char_eq (hτ_pos i) xj hxj_cont f φ_Lp hφ hf_mem hflp t ht s hs
    have hint_eq : ∀ (r : ℝ) (a : ℝ), a ∈ Set.Icc (-1 : ℝ) 0 →
        (∫ θ in a..(0 : ℝ), (f r : ℝ → ℝ) θ) =
          ∫ θ in a..(0 : ℝ), ((x_pie r).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx := by
      intro r a ha
      have hsub : Set.uIoc a 0 ⊆ Set.Icc (-1 : ℝ) 0 := by
        rw [Set.uIoc_of_le ha.2]
        exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha.1)
      have hae0 : ∀ᵐ θ ∂volume.restrict (Set.Icc (-1 : ℝ) 0),
          ((pieCoordLpCLM idx (x_pie r) : MeasureTheory.Lp ℝ 2 unitMeasure) : ℝ → ℝ) θ =
            ((x_pie r).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx :=
        pieCoordLpCLM_ae idx (x_pie r)
      have hae_vol := (ae_restrict_iff' measurableSet_Icc).mp hae0
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_vol] with θ hθ hθ_u
      exact hθ (hsub hθ_u)
    refine ⟨fun hnn => ?_, fun hnp => ?_⟩
    · have h1 := hchar.1 hnn
      rw [hint_eq t s hs] at h1
      exact h1
    · have h1 := hchar.2 hnp
      have hst_mem : s + t / τ i ∈ Set.Icc (-1 : ℝ) 0 := by
        have h1 : 0 ≤ t / τ i := div_nonneg ht (hτ_pos i).le
        have h2 : t / τ i ≤ -s := (div_le_iff₀ (hτ_pos i)).mpr (by linarith)
        exact ⟨by linarith [hs.1], by linarith⟩
      rw [hint_eq t s hs, hint_eq 0 (s + t / τ i) hst_mem] at h1
      exact h1
  exact ⟨fun hnn => WithLp.ofLp_injective _ (funext fun j => (hcoord j).1 hnn),
    fun hnp => WithLp.ofLp_injective _ (funext fun j => (hcoord j).2 hnp)⟩

private lemma fourPI_Q1_sum_eq {K p m : ℕ} (M₀ : Matrix (Fin p) (Fin m) ℝ)
    (Mᵢ : Fin K → Matrix (Fin p) (Fin m) ℝ)
    (v : RL2 m (m * K)) (x_del : Fin K → EuclideanSpace ℝ (Fin m))
    (hx_del : ∀ k : Fin K, x_del k = pieChannelFun v k (-1)) (i : Fin p) :
    (∑ j : Fin m, (M₀ + ∑ k : Fin K, Mᵢ k) i j * v.ofLp.1.ofLp j) +
      (∑ idx : Fin (m * K), ∫ θ,
        Polynomial.eval θ (Polynomial.C (-Mᵢ (finProdFinEquiv.symm idx).2 i
          (finProdFinEquiv.symm idx).1)) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
      (Matrix.toEuclideanLin M₀ v.ofLp.1).ofLp i +
        ∑ k : Fin K, (Matrix.toEuclideanLin (Mᵢ k) (x_del k)).ofLp i := by
  have hint_idx : ∀ idx : Fin (m * K),
      (∫ θ, Polynomial.eval θ (Polynomial.C (-Mᵢ (finProdFinEquiv.symm idx).2 i
          (finProdFinEquiv.symm idx).1)) *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
      (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
        (v.ofLp.1.ofLp (finProdFinEquiv.symm idx).1 -
          (x_del (finProdFinEquiv.symm idx).2).ofLp (finProdFinEquiv.symm idx).1) := by
    intro idx
    let rk := finProdFinEquiv.symm idx
    have hcongr : (∫ θ, Polynomial.eval θ (Polynomial.C (-Mᵢ rk.2 i rk.1)) *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
        (-Mᵢ rk.2 i rk.1) *
          ∫ θ in (-1 : ℝ)..(0 : ℝ),
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx := by
      simp only [Polynomial.eval_C, integral_const_mul, unitMeasure_def,
        unitIntervalNeg_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    rw [hcongr, hx_del rk.2, pieChannelFun_apply]
    have hidx : finProdFinEquiv (rk.1, rk.2) = idx := finProdFinEquiv.apply_symm_apply idx
    rw [hidx]
    ring
  rw [Finset.sum_congr rfl fun idx _ => hint_idx idx]
  have hsplit : (∑ idx : Fin (m * K),
      (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
        (v.ofLp.1.ofLp (finProdFinEquiv.symm idx).1 -
          (x_del (finProdFinEquiv.symm idx).2).ofLp (finProdFinEquiv.symm idx).1)) =
      ∑ k : Fin K, ∑ j : Fin m,
        (-Mᵢ k i j) * (v.ofLp.1.ofLp j - (x_del k).ofLp j) := by
    refine Eq.trans (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin K =>
      (-Mᵢ p.2 i p.1) * (v.ofLp.1.ofLp p.1 - (x_del p.2).ofLp p.1))) ?_
    exact Fintype.sum_prod_type_right _
  rw [hsplit]
  have h1 : (∑ j : Fin m, (M₀ + ∑ k : Fin K, Mᵢ k) i j * v.ofLp.1.ofLp j) =
      (∑ j : Fin m, M₀ i j * v.ofLp.1.ofLp j) +
        ∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * v.ofLp.1.ofLp j := by
    simp only [Matrix.add_apply, Matrix.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : (∑ k : Fin K, ∑ j : Fin m, (-Mᵢ k i j) * (v.ofLp.1.ofLp j - (x_del k).ofLp j)) =
      -(∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * v.ofLp.1.ofLp j) +
        ∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * (x_del k).ofLp j := by
    simp only [neg_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [h1, h2]
  have hM0 : (Matrix.toEuclideanLin M₀ v.ofLp.1).ofLp i = ∑ j : Fin m, M₀ i j * v.ofLp.1.ofLp j :=
    rfl
  have hMi : ∀ k : Fin K, (Matrix.toEuclideanLin (Mᵢ k) (x_del k)).ofLp i =
      ∑ j : Fin m, Mᵢ k i j * (x_del k).ofLp j := fun _ => rfl
  rw [hM0]
  simp_rw [hMi]
  ring

private lemma memLp_affine_div_Icc {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : MemLp f 2 unitMeasure) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun r => τ⁻¹ • f (r / τ)) 2 (volume.restrict (Set.Icc (-τ) 0)) := by
  let g₀ : ℝ → EuclideanSpace ℝ (Fin m) := Set.indicator (Set.Icc (-1 : ℝ) 0) f
  have hg₀ : MemLp g₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hf
  let ψ : ℝ → ℝ := fun r => τ⁻¹ * r
  have hmap : Measure.map ψ volume = ENNReal.ofReal τ • volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hτ.ne'), inv_inv, abs_of_pos hτ]
  have hqmp : QuasiMeasurePreserving ψ volume volume :=
    ⟨(measurable_const_mul τ⁻¹).aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  have hg₀_map : AEStronglyMeasurable g₀ (Measure.map ψ volume) := by
    rw [hmap]
    exact hg₀.aestronglyMeasurable.smul_measure _
  have heLp_vol : eLpNorm (fun r => τ⁻¹ • g₀ (ψ r)) 2 volume < ⊤ := by
    have heLp1 : eLpNorm (g₀ ∘ ψ) 2 volume < ⊤ := by
      rw [← eLpNorm_map_measure hg₀_map hqmp.aemeasurable, hmap,
        eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hτ)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hg₀.eLpNorm_lt_top
    have hmem0 : MemLp (g₀ ∘ ψ) 2 volume := by
      rw [memLp_iff]
      exact heLp1
    exact (hmem0.const_smul τ⁻¹).eLpNorm_lt_top
  have hcongr_ae : (fun r => τ⁻¹ • f (r / τ)) =ᵐ[volume.restrict (Set.Icc (-τ) 0)]
      fun r => τ⁻¹ • g₀ (ψ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hmem : ψ r ∈ Set.Icc (-1 : ℝ) 0 := by
      refine ⟨?_, ?_⟩
      · dsimp only [ψ]
        rw [← div_eq_inv_mul, le_div_iff₀ hτ]
        linarith [hr.1]
      · dsimp only [ψ]
        rw [← div_eq_inv_mul]
        exact div_nonpos_of_nonpos_of_nonneg hr.2 hτ.le
    simp [g₀, Set.indicator_of_mem hmem, ψ, div_eq_inv_mul]
  rw [memLp_iff, eLpNorm_congr_ae hcongr_ae]
  exact lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) heLp_vol

public section

/-! ### Converse DDE–PIE Equivalence (Lemma 3) -/

/-- Converse direction of the DDE–PIE equivalence (Lemma 3):
given a solution $(\mathbf{x}, y)$ of the PIE (Equation (5)) with input
$u \in L_{2, \mathrm{loc}}[0, \infty)$ such that the initial delay channels
$\phi_i(0, s) = x(0) - \int_s^0 \mathbf{x}_{2, i}(0, \theta)\,d\theta$ agree on overlapping
history intervals $[-\min(\tau_i, \tau_j), 0]$, the trajectory $x(t) = \mathbf{x}_1(t)$ extends
by $x_0(r) = \phi_{k_{\max}}(0, r/\tau_{\max})$ to a solution of the multi-delay DDE
(Equation (1)). -/
theorem pie_to_dde_sol {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (hτ_cov : (K = 0 ∧ τ_max = 0) ∨ ∃ kmax : Fin K, τ kmax = τ_max)
    (x_pie : ℝ → RL2 m (m * K))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (hu : ∀ T : ℝ, 0 ≤ T → MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsPIESol (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ) x_pie u y)
    (hcompat : ∀ (i j : Fin K) (r : ℝ), -τ i ≤ r → -τ j ≤ r → r ≤ 0 →
      pieChannelFun (x_pie 0) i (r / τ i) = pieChannelFun (x_pie 0) j (r / τ j)) :
    ∃ (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m)),
      IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx u y ∧
      (∀ t : ℝ, 0 ≤ t → x t = (x_pie t).ofLp.1) ∧
      (∀ i : Fin K, ∀ r ∈ Set.Icc (-τ i) 0, x₀ r = pieChannelFun (x_pie 0) i (r / τ i)) := by
  let fstCLM : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (L2Vec (m * K))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (L2Vec (m * K))).toContinuousLinearMap
  have hx_top_cont : ContinuousOn (fun r => (x_pie r).ofLp.1) (Set.Ici 0) :=
    pie_fst_continuousOn A Aᵢ B C Cᵢ τ x_pie u y hsol
  rcases hτ_cov with ⟨rfl, rfl⟩ | ⟨kmax, hkmax⟩
  · let x₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun _ => (x_pie 0).ofLp.1
    let rhs0 : EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin A) (x₀ 0) + (Matrix.toEuclideanLin B) (u 0)
    let dx₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun r => if r = 0 then rhs0 else 0
    let x : ℝ → EuclideanSpace ℝ (Fin m) := fun t => if 0 ≤ t then (x_pie t).ofLp.1 else x₀ t
    let dx : ℝ → EuclideanSpace ℝ (Fin m) := fun t =>
      if t < 0 then dx₀ t
      else (Matrix.toEuclideanLin A) (x t) +
        (∑ i : Fin 0, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) +
        (Matrix.toEuclideanLin B) (u t)
    have hIcc_zero : (volume.restrict (Set.Icc (-0 : ℝ) 0)) = 0 := by
      simp [Set.Icc_self]
    have hsob : IsSobolevHistory 0 x₀ dx₀ := by
      refine ⟨by rw [hIcc_zero, memLp_iff]; simp, fun a b ha hab hb => ?_⟩
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      subst ha0 hb0
      simp
    have hx_init : ∀ t ∈ Set.Icc (-0 : ℝ) 0, x t = x₀ t ∧ dx t = dx₀ t := by
      intro t ht
      have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst ht0
      simp [x, dx, dx₀, rhs0, x₀]
    have hx_cont : ContinuousOn x (Set.Ici 0) := by
      refine hx_top_cont.congr fun t ht => ?_
      simp [x, Set.mem_Ici.mp ht]
    have hdx_eq_top : ∀ t : ℝ, 0 ≤ t →
        dx t = (pieA A Aᵢ τ (x_pie t) + pieB 0 B (u t)).ofLp.1 := by
      intro t ht
      have hnt : ¬ t < 0 := not_lt.mpr ht
      simp only [dx, hnt, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      ext j
      rw [pieA_def, pieB_def, ContinuousLinearMap.comp_apply]
      simp only [WithLp.ofLp_add, Prod.fst_add, Pi.add_apply]
      rw [FourPIParams.toCLM_apply_fst, FourPIParams.toCLM_apply_fst,
        pieAParams_def, pieBParams_def]
      simp only [Nat.mul_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        rl2ZeroEquiv_apply, mkRL2_fst]
      have hx_t : x t = (x_pie t).ofLp.1 := by simp [x, ht]
      rw [← hx_t]
      rfl
    have hdx_mem : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (volume.restrict (Set.Icc (-0 : ℝ) T)) := by
      intro T hT
      have hAx_cont : ContinuousOn (fun t => (Matrix.toEuclideanLin A) (x t)) (Set.Icc 0 T) :=
        ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional).comp_continuousOn
          (hx_cont.mono Set.Icc_subset_Ici_self)
      have hAx_mem : MemLp (fun t => (Matrix.toEuclideanLin A) (x t)) 2
          (volume.restrict (Set.Icc 0 T)) := continuousOn_memLp_Icc hAx_cont
      have hBu_mem : MemLp (fun t => (Matrix.toEuclideanLin B) (u t)) 2
          (volume.restrict (Set.Icc 0 T)) :=
        ((Matrix.toEuclideanLin B).toContinuousLinearMap).comp_memLp' (hu T hT)
      have hsum_mem : MemLp (fun t => (Matrix.toEuclideanLin A) (x t) +
          (Matrix.toEuclideanLin B) (u t)) 2 (volume.restrict (Set.Icc 0 T)) :=
        hAx_mem.add hBu_mem
      have hcongr : dx =ᵐ[volume.restrict (Set.Icc (-0 : ℝ) T)]
          fun t => (Matrix.toEuclideanLin A) (x t) + (Matrix.toEuclideanLin B) (u t) := by
        rw [neg_zero]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hnt : ¬ t < 0 := not_lt.mpr ht.1
        simp [dx, hnt]
      rw [neg_zero] at hcongr ⊢
      exact hsum_mem.ae_eq hcongr.symm
    have hftc : ∀ a b : ℝ, -0 ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a := by
      intro a b ha hab
      have ha0 : 0 ≤ a := by linarith
      have hb0 : 0 ≤ b := le_trans ha0 hab
      have hg_int : IntervalIntegrable (fun r => pieA A Aᵢ τ (x_pie r) + pieB 0 B (u r))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact ((hsol.1 b hb0).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha0))
            le_rfl)
      have hcomm := fstCLM.intervalIntegral_comp_comm hg_int
      have hcongr : ∫ r in a..b, dx r =
          ∫ r in a..b, fstCLM (pieA A Aᵢ τ (x_pie r) + pieB 0 B (u r)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hab] at hr
        exact hdx_eq_top r (le_trans ha0 hr.1)
      have hxb : x b = (x_pie b).ofLp.1 := by simp [x, hb0]
      have hxa : x a = (x_pie a).ofLp.1 := by simp [x, ha0]
      rw [hcongr, hcomm, hsol.2.1 a b ha0 hab, map_sub]
      change (pieT 0 m (x_pie b)).ofLp.1 - (pieT 0 m (x_pie a)).ofLp.1 = x b - x a
      rw [pieT_fst_eq, pieT_fst_eq, hxb, hxa]
    refine ⟨x₀, dx₀, x, dx, ⟨hsob, hx_init, hdx_mem, hftc, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht
      simp [dx, not_lt.mpr ht]
    · intro t ht
      rw [hsol.2.2 t ht, pieC_def]
      ext j
      simp only [Nat.mul_zero, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        rl2ZeroEquiv_symm_apply, FourPIParams.toCLM_apply_fst, pieCParams_def,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hx_t : x t = (x_pie t).ofLp.1 := by simp [x, ht]
      rw [← hx_t]
      rfl
    · intro t ht; simp [x, ht]
    · intro i; exact Fin.elim0 i
  · let f₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun θ =>
      WithLp.toLp 2 fun j : Fin m =>
        ((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax))
    have hf₀_mem : MemLp f₀ 2 unitMeasure := by
      have hcomp : ∀ j : Fin m,
          MemLp (fun θ =>
            ((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax)))
            2 unitMeasure := fun j =>
        (Lp.memLp (pieCoordLpCLM (finProdFinEquiv (j, kmax)) (x_pie 0))).ae_eq
          (pieCoordLpCLM_ae (finProdFinEquiv (j, kmax)) (x_pie 0))
      have hsum : f₀ = fun θ => ∑ j : Fin m,
          (((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax))) •
            (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
        funext θ; ext j; simp [f₀, Pi.single_apply]
      rw [hsum]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have hins : (fun θ => ∑ j ∈ insert a S,
            (((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ
              (finProdFinEquiv (j, kmax))) • (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) =
            fun θ =>
              ((((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ
                (finProdFinEquiv (a, kmax))) • (WithLp.toLp 2 (Pi.single a (1 : ℝ)))) +
              ∑ j ∈ S,
                (((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ
                  (finProdFinEquiv (j, kmax))) • (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
          funext θ; exact Finset.sum_insert ha
        rw [hins]
        set e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
        refine MemLp.add ?_ ih
        refine ((hcomp a).norm.const_mul ‖e‖).mono'
          ((hcomp a).aestronglyMeasurable.smul_const e) ?_
        filter_upwards with θ
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
    let x₀ : ℝ → EuclideanSpace ℝ (Fin m) :=
      fun r => pieChannelFun (x_pie 0) kmax (r / τ kmax)
    let rhs0 : EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin A) (x₀ 0) +
        (∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x₀ (-τ i))) +
        (Matrix.toEuclideanLin B) (u 0)
    let dx₀_raw : ℝ → EuclideanSpace ℝ (Fin m) := fun r => (τ kmax)⁻¹ • f₀ (r / τ kmax)
    let dx₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun r => if r = 0 then rhs0 else dx₀_raw r
    have hdx₀_mem : MemLp dx₀ 2 (volume.restrict (Set.Icc (-τ_max) 0)) := by
      have hmem_raw : MemLp dx₀_raw 2 (volume.restrict (Set.Icc (-τ_max) 0)) := by
        rw [← hkmax]
        exact memLp_affine_div_Icc f₀ hf₀_mem (hτ_pos kmax)
      have hae_sing : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton 0
      have hae : dx₀_raw =ᵐ[volume.restrict (Set.Icc (-τ_max) 0)] dx₀ := by
        filter_upwards [ae_restrict_of_ae hae_sing] with r hr
        have hr0 : r ≠ 0 := by simpa using hr
        simp [dx₀, hr0]
      exact hmem_raw.ae_eq hae
    have hdx₀_ftc : ∀ a b : ℝ, -τ_max ≤ a → a ≤ b → b ≤ 0 →
        ∫ r in a..b, dx₀ r = x₀ b - x₀ a := by
      intro a b ha hab hb
      have hcongr : (∫ r in a..b, dx₀ r) = ∫ r in a..b, dx₀_raw r := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae_sing : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
        filter_upwards [hae_sing] with r hr _
        have hr0 : r ≠ 0 := by simpa using hr
        simp [dx₀, hr0]
      rw [hcongr]
      ext j
      let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := coordScalCLM j
      have hint_raw : IntervalIntegrable dx₀_raw volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hm : Integrable dx₀_raw (volume.restrict (Set.Icc (-τ_max) 0)) := by
          rw [← hkmax]
          exact (memLp_affine_div_Icc f₀ hf₀_mem (hτ_pos kmax)).integrable one_le_two
        exact IntegrableOn.mono_set hm (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb))
      have hcomm := proj.intervalIntegral_comp_comm hint_raw
      change proj (∫ r in a..b, dx₀_raw r) = (x₀ b).ofLp j - (x₀ a).ofLp j
      rw [← hcomm]
      have hproj_eq : (fun r => proj (dx₀_raw r)) = fun r =>
          (τ kmax)⁻¹ * (f₀ (r / τ kmax)).ofLp j := by
        funext r
        simp [proj, coordScalCLM_apply, dx₀_raw]
      rw [hproj_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun θ => (f₀ θ).ofLp j) (hτ_pos kmax).ne', smul_eq_mul]
      have hτne : τ kmax ≠ 0 := (hτ_pos kmax).ne'
      have hcancel : (τ kmax)⁻¹ * (τ kmax *
          ∫ θ in (a / τ kmax)..(b / τ kmax), (f₀ θ).ofLp j) =
          ∫ θ in (a / τ kmax)..(b / τ kmax), (f₀ θ).ofLp j := by
        rw [← mul_assoc, inv_mul_cancel₀ hτne, one_mul]
      rw [hcancel]
      have hint_f0 : IntervalIntegrable (fun θ => (f₀ θ).ofLp j) volume (-1) 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact IntegrableOn.mono_set (integrable_bot_coord (x_pie 0) (finProdFinEquiv (j, kmax)))
          Set.Ioc_subset_Icc_self
      have ha_div : a / τ kmax ∈ Set.Icc (-1 : ℝ) 0 := by
        refine ⟨(le_div_iff₀ (hτ_pos kmax)).mpr (by linarith [hkmax]),
          div_nonpos_of_nonpos_of_nonneg (le_trans hab hb) (hτ_pos kmax).le⟩
      have hb_div : b / τ kmax ∈ Set.Icc (-1 : ℝ) 0 := by
        refine ⟨(le_div_iff₀ (hτ_pos kmax)).mpr (by linarith [hkmax]),
          div_nonpos_of_nonpos_of_nonneg hb (hτ_pos kmax).le⟩
      have hab_int : IntervalIntegrable (fun θ => (f₀ θ).ofLp j) volume
          (a / τ kmax) (b / τ kmax) := by
        refine hint_f0.mono_set ?_
        rw [Set.uIcc_of_le (div_le_div_of_nonneg_right hab (hτ_pos kmax).le),
          Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc ha_div.1 hb_div.2
      have hib : IntervalIntegrable (fun θ => (f₀ θ).ofLp j) volume (b / τ kmax) 0 := by
        refine hint_f0.mono_set ?_
        rw [Set.uIcc_of_le hb_div.2, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left hb_div.1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hab_int hib
      change (∫ θ in (a / τ kmax)..(b / τ kmax), (f₀ θ).ofLp j) =
        ((x_pie 0).ofLp.1.ofLp j - ∫ θ in (b / τ kmax)..0,
          ((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax))) -
        ((x_pie 0).ofLp.1.ofLp j - ∫ θ in (a / τ kmax)..0,
          ((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax)))
      have hf0_j : ∀ θ : ℝ, (f₀ θ).ofLp j =
          ((x_pie 0).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ (finProdFinEquiv (j, kmax)) :=
        fun _ => rfl
      simp_rw [hf0_j] at hsplit ⊢
      linarith
    have hx₀_cont : ContinuousOn x₀ (Set.Icc (-τ_max) 0) := by
      have hint_dx₀ : IntegrableOn dx₀ (Set.uIcc (-τ_max) 0) volume := by
        rw [Set.uIcc_of_le (neg_nonpos.mpr hτ_max)]
        exact hdx₀_mem.integrable one_le_two
      have hprim : ContinuousOn (fun r => ∫ s in (-τ_max)..r, dx₀ s) (Set.Icc (-τ_max) 0) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval hint_dx₀
        rwa [Set.uIcc_of_le (neg_nonpos.mpr hτ_max)] at h1
      have heq : Set.EqOn x₀ (fun r => x₀ (-τ_max) + ∫ s in (-τ_max)..r, dx₀ s)
          (Set.Icc (-τ_max) 0) := by
        intro r hr
        dsimp only
        rw [hdx₀_ftc (-τ_max) r le_rfl hr.1 hr.2]
        abel
      exact (continuousOn_const.add hprim).congr heq
    let x : ℝ → EuclideanSpace ℝ (Fin m) := fun t => if 0 ≤ t then (x_pie t).ofLp.1 else x₀ t
    let dx : ℝ → EuclideanSpace ℝ (Fin m) := fun t =>
      if t < 0 then dx₀ t
      else (Matrix.toEuclideanLin A) (x t) +
        (∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) +
        (Matrix.toEuclideanLin B) (u t)
    have hx₀_zero : x₀ 0 = (x_pie 0).ofLp.1 := by
      dsimp only [x₀]
      rw [zero_div, pieChannelFun_zero]
    have hx_on_Icc : Set.EqOn x x₀ (Set.Icc (-τ_max) 0) := by
      intro t ht
      dsimp only [x]
      split_ifs with ht0
      · have hteq : t = 0 := le_antisymm ht.2 ht0
        rw [hteq, hx₀_zero]
      · rfl
    have hx_on_Ici : Set.EqOn x (fun t => (x_pie t).ofLp.1) (Set.Ici 0) := by
      intro t ht
      simp [x, Set.mem_Ici.mp ht]
    have hx_cont : ContinuousOn x (Set.Ici (-τ_max)) := by
      have hunion : Set.Icc (-τ_max) 0 ∪ Set.Ici 0 = Set.Ici (-τ_max) := by
        ext r
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · linarith [hτ_max]
        · intro h1
          rcases le_total r 0 with hr | hr
          · exact Or.inl ⟨h1, hr⟩
          · exact Or.inr hr
      rw [← hunion]
      exact (hx₀_cont.congr hx_on_Icc).union_of_isClosed (hx_top_cont.congr hx_on_Ici)
        isClosed_Icc isClosed_Ici
    have hx_compat : ∀ i : Fin K, ∀ r ∈ Set.Icc (-τ i) 0,
        x₀ r = pieChannelFun (x_pie 0) i (r / τ i) := by
      intro i r hr
      dsimp only [x₀]
      refine hcompat kmax i r ?_ hr.1 hr.2
      have h1 : -τ_max ≤ -τ i := neg_le_neg (hτ_le i)
      linarith [hkmax, hr.1]
    have hchan_del : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K,
        pieChannelFun (x_pie t) i (-1) = x (t - τ i) := by
      intro t ht i
      have hchar := piesol_channel_transport A Aᵢ B C Cᵢ τ hτ_pos x_pie u y hsol t ht i
        (-1) ⟨le_rfl, by norm_num⟩
      rcases le_total 0 (t - τ i) with hpos | hneg
      · have h1 := hchar.1 (by linarith)
        rw [show t + (-1 : ℝ) * τ i = t - τ i by ring] at h1
        rw [h1]
        simp [x, hpos]
      · have h1 := hchar.2 (by linarith)
        have harg : (-1 : ℝ) + t / τ i = (t - τ i) / τ i := by
          field_simp [(hτ_pos i).ne']
          ring
        rw [h1, harg]
        have hmem_i : t - τ i ∈ Set.Icc (-τ i) 0 := ⟨by linarith, hneg⟩
        rw [← hx_compat i (t - τ i) hmem_i]
        rcases eq_or_lt_of_le hneg with h0 | hlt
        · rw [h0, hx₀_zero]
          simp [x]
        · have hnot : ¬ 0 ≤ t - τ i := not_le.mpr hlt
          simp [x, hnot]
    have hdx_eq_top : ∀ t : ℝ, 0 ≤ t →
        dx t = (pieA A Aᵢ τ (x_pie t) + pieB K B (u t)).ofLp.1 := by
      intro t ht
      have hnt : ¬ t < 0 := not_lt.mpr ht
      simp only [dx, hnt, ↓reduceIte]
      ext j
      rw [pieA_def, pieB_def, ContinuousLinearMap.comp_apply]
      simp only [WithLp.ofLp_add, Prod.fst_add, Pi.add_apply]
      rw [FourPIParams.toCLM_apply_fst, FourPIParams.toCLM_apply_fst,
        pieAParams_def, pieBParams_def]
      simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul,
        MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        rl2ZeroEquiv_apply, mkRL2_fst]
      have hQ := fourPI_Q1_sum_eq A Aᵢ (x_pie t) (fun k => x (t - τ k))
        (fun k => (hchan_del t ht k).symm) j
      have hxt : x t = (x_pie t).ofLp.1 := by simp [x, ht]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [hxt, ← hQ]
      rfl
    have hx_init : ∀ t ∈ Set.Icc (-τ_max) 0, x t = x₀ t ∧ dx t = dx₀ t := by
      intro t ht
      refine ⟨hx_on_Icc ht, ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hneg : ∀ i : Fin K, ¬ τ i ≤ 0 := fun i => not_le.mpr (hτ_pos i)
        simp only [dx, lt_self_iff_false, ↓reduceIte, zero_sub, dx₀, x, le_rfl,
          neg_nonneg, hneg]
        dsimp only [rhs0]
        rw [← hx₀_zero]
      · simp [dx, hlt]
    have hdx_mem : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (volume.restrict (Set.Icc (-τ_max) T)) := by
      intro T hT
      have hAx_cont : ContinuousOn (fun t => (Matrix.toEuclideanLin A) (x t)) (Set.Icc 0 T) :=
        ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional).comp_continuousOn
          (hx_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      have hAi_cont : ContinuousOn
          (fun t => ∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) (Set.Icc 0 T) := by
        induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert i S hi ih =>
          have hterm : ContinuousOn (fun t => (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i)))
              (Set.Icc 0 T) :=
            ((Matrix.toEuclideanLin (Aᵢ i)).continuous_of_finiteDimensional).comp_continuousOn
              (hx_cont.comp (continuous_id.sub continuous_const).continuousOn
                fun t ht => by change -τ_max ≤ t - τ i; linarith [ht.1, hτ_le i])
          have hsum : (fun t => ∑ k ∈ insert i S,
                (Matrix.toEuclideanLin (Aᵢ k)) (x (t - τ k))) =
              fun t => (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i)) +
                ∑ k ∈ S, (Matrix.toEuclideanLin (Aᵢ k)) (x (t - τ k)) := by
            funext t; exact Finset.sum_insert hi
          rw [hsum]
          exact hterm.add ih
      have hAx_mem : MemLp (fun t => (Matrix.toEuclideanLin A) (x t) +
            ∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i)))
          2 (volume.restrict (Set.Icc 0 T)) :=
        continuousOn_memLp_Icc (hAx_cont.add hAi_cont)
      have hBu_mem : MemLp (fun t => (Matrix.toEuclideanLin B) (u t)) 2
          (volume.restrict (Set.Icc 0 T)) :=
        ((Matrix.toEuclideanLin B).toContinuousLinearMap).comp_memLp' (hu T hT)
      have hpos_mem : MemLp dx 2 (volume.restrict (Set.Icc 0 T)) := by
        have hcongr : dx =ᵐ[volume.restrict (Set.Icc 0 T)]
            fun t => (Matrix.toEuclideanLin A) (x t) +
              (∑ i : Fin K, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) +
              (Matrix.toEuclideanLin B) (u t) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [dx, not_lt.mpr ht.1]
        exact (hAx_mem.add hBu_mem).ae_eq hcongr.symm
      have hi1 : MemLp (Set.indicator (Set.Icc (-τ_max) 0) dx) 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
          (hdx₀_mem.ae_eq (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact (hx_init t ht).2.symm))
      have hi2 : MemLp (Set.indicator (Set.Ioc 0 T) dx) 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
          (hpos_mem.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      have hind_eq : Set.indicator (Set.Icc (-τ_max) T) dx =
          Set.indicator (Set.Icc (-τ_max) 0) dx + Set.indicator (Set.Ioc 0 T) dx := by
        funext t
        by_cases h1 : t ∈ Set.Icc (-τ_max) 0
        · have h12 : t ∈ Set.Icc (-τ_max) T := ⟨h1.1, le_trans h1.2 hT⟩
          have hn2 : t ∉ Set.Ioc 0 T := fun ht => not_le.mpr ht.1 h1.2
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h12, Set.indicator_of_notMem hn2]
        · by_cases h2 : t ∈ Set.Ioc 0 T
          · have h12 : t ∈ Set.Icc (-τ_max) T := ⟨by linarith [h2.1, hτ_max], h2.2⟩
            simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h12]
          · have hn12 : t ∉ Set.Icc (-τ_max) T := by
              intro ht
              rcases le_total t 0 with ht0 | ht0
              · exact h1 ⟨ht.1, ht0⟩
              · rcases eq_or_lt_of_le ht0 with rfl | hpos
                · exact h1 ⟨by linarith, le_rfl⟩
                · exact h2 ⟨hpos, ht.2⟩
            simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem hn12]
      rw [← memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet, hind_eq]
      exact hi1.add hi2
    have hftc_pos : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a := by
      intro a b ha hab
      have hb : 0 ≤ b := le_trans ha hab
      have hg_int : IntervalIntegrable (fun r => pieA A Aᵢ τ (x_pie r) + pieB K B (u r))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact ((hsol.1 b hb).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha))
            le_rfl)
      have hcomm := fstCLM.intervalIntegral_comp_comm hg_int
      have hcongr : ∫ r in a..b, dx r =
          ∫ r in a..b, fstCLM (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hab] at hr
        exact hdx_eq_top r (le_trans ha hr.1)
      rw [hcongr, hcomm, hsol.2.1 a b ha hab, map_sub]
      change (pieT K m (x_pie b)).ofLp.1 - (pieT K m (x_pie a)).ofLp.1 = x b - x a
      rw [pieT_fst_eq, pieT_fst_eq, hx_on_Ici hb, hx_on_Ici ha]
    have hftc : ∀ a b : ℝ, -τ_max ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a := by
      intro a b ha hab
      rcases le_total 0 a with ha0 | ha0
      · exact hftc_pos a b ha0 hab
      · rcases le_total b 0 with hb0 | hb0
        · have hcongr : (∫ r in a..b, dx r) = ∫ r in a..b, dx₀ r := by
            have hs : Set.uIoc a b ⊆ Set.Icc (-τ_max) 0 := by
              rw [Set.uIoc_of_le hab]
              exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb0)
            exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => (hx_init r (hs hr)).2)
          rw [hcongr, hdx₀_ftc a b ha hab hb0,
            hx_on_Icc ⟨ha, le_trans hab hb0⟩, hx_on_Icc ⟨le_trans ha hab, hb0⟩]
        · have hdx_int1 : IntervalIntegrable dx volume a 0 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0]
            have hm : Integrable dx (volume.restrict (Set.Icc (-τ_max) 0)) :=
              (hdx_mem 0 le_rfl).integrable one_le_two
            exact IntegrableOn.mono_set hm
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha))
          have hdx_int2 : IntervalIntegrable dx volume 0 b := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0]
            have hm : Integrable dx (volume.restrict (Set.Icc (-τ_max) b)) :=
              (hdx_mem b hb0).integrable one_le_two
            exact IntegrableOn.mono_set hm
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith)))
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hdx_int1 hdx_int2
          have hi1 : ∫ r in a..0, dx r = x 0 - x a := by
            have hcongr : (∫ r in a..0, dx r) = ∫ r in a..0, dx₀ r := by
              have hs : Set.uIoc a 0 ⊆ Set.Icc (-τ_max) 0 := by
                rw [Set.uIoc_of_le ha0]
                exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha)
              exact intervalIntegral.integral_congr_ae
                (ae_of_all _ fun r hr => (hx_init r (hs hr)).2)
            rw [hcongr, hdx₀_ftc a 0 ha ha0 le_rfl,
              hx_on_Icc ⟨ha, ha0⟩, hx_on_Icc ⟨neg_nonpos.mpr hτ_max, le_rfl⟩]
          have hi2 : ∫ r in 0..b, dx r = x b - x 0 := hftc_pos 0 b le_rfl hb0
          rw [← hsplit, hi1, hi2]
          abel
    refine ⟨x₀, dx₀, x, dx, ⟨⟨hdx₀_mem, hdx₀_ftc⟩, hx_init, hdx_mem, hftc, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht
      simp [dx, not_lt.mpr ht]
    · intro t ht
      rw [hsol.2.2 t ht, pieC_def]
      ext j
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
        FourPIParams.toCLM_apply_fst, pieCParams_def]
      have hQ := fourPI_Q1_sum_eq C Cᵢ (x_pie t) (fun k => x (t - τ k))
        (fun k => (hchan_del t ht k).symm) j
      have hxt : x t = (x_pie t).ofLp.1 := hx_on_Ici ht
      simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply]
      rw [hxt]
      exact hQ
    · intro t ht; exact hx_on_Ici ht
    · exact hx_compat

/-! ### Exponential Stability Transfer from PIE to DDE (Lemma 6) -/

private lemma historyLInfNorm_bddAbove {m : ℕ} {τ_max : ℝ} (hτ_max : 0 ≤ τ_max)
    {x₀ dx₀ : ℝ → EuclideanSpace ℝ (Fin m)} (hsob : IsSobolevHistory τ_max x₀ dx₀) :
    BddAbove ((fun t => ‖x₀ t‖) '' Set.Icc (-τ_max) 0) := by
  have hdx₀_int : IntegrableOn dx₀ (Set.uIcc (-τ_max) 0) volume := by
    rw [Set.uIcc_of_le (neg_nonpos.mpr hτ_max)]
    exact hsob.1.integrable one_le_two
  have hprim : ContinuousOn (fun r => ∫ s in (-τ_max)..r, dx₀ s) (Set.Icc (-τ_max) 0) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval hdx₀_int
    rwa [Set.uIcc_of_le (neg_nonpos.mpr hτ_max)] at h1
  have hx₀_cont : ContinuousOn x₀ (Set.Icc (-τ_max) 0) := by
    have heq : Set.EqOn x₀ (fun r => x₀ (-τ_max) + ∫ s in (-τ_max)..r, dx₀ s)
        (Set.Icc (-τ_max) 0) := by
      intro r hr
      dsimp only
      rw [hsob.2 (-τ_max) r le_rfl hr.1 hr.2]
      abel
    exact (continuousOn_const.add hprim).congr heq
  exact (isCompact_Icc.image_of_continuousOn hx₀_cont.norm).bddAbove

private lemma norm_le_historyLInfNorm {m : ℕ} {τ_max : ℝ} (hτ_max : 0 ≤ τ_max)
    {x₀ dx₀ : ℝ → EuclideanSpace ℝ (Fin m)} (hsob : IsSobolevHistory τ_max x₀ dx₀)
    {r : ℝ} (hr : r ∈ Set.Icc (-τ_max) 0) :
    ‖x₀ r‖ ≤ historyLInfNorm τ_max x₀ :=
  le_csSup (historyLInfNorm_bddAbove hτ_max hsob) ⟨r, hr, rfl⟩

/-- Exponential stability of a PIE implies exponential stability of the associated multi-delay
DDE with the same decay rate $\alpha > 0$ (Lemma 6, of Braghini,
Tognetti, and Peet, `arXiv:2605.16631v1`). -/
theorem pie_exp_stable_implies_dde {K m n_u n_y n_u' n_y' : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    {B_op : EuclideanSpace ℝ (Fin n_u') →L[ℝ] RL2 m (m * K)}
    {C_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_y')}
    {α : ℝ} (hstable : IsPIEExpStable (pieT K m) (pieA A Aᵢ τ) B_op C_op α) :
    IsDDEExpStable A Aᵢ B C Cᵢ τ τ_max α := by
  rcases hstable with ⟨hα, M, hM, hbound⟩
  refine ⟨hα, M * (1 + (K : ℝ)), mul_pos hM (by positivity), ?_⟩
  intro x₀ dx₀ x dx y hsol t ht
  obtain ⟨hpie, _hxt_prop⟩ := dde_to_pie_sol A Aᵢ B C Cᵢ τ τ_max hτ_max hτ_pos hτ_le x₀ dx₀ x dx
    (fun _ => 0) (fun _ _ => MemLp.zero) y hsol
  set x_pie : ℝ → RL2 m (m * K) := fun r =>
    if hr : 0 ≤ r then ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 r hr else 0
  have hpie' : IsPIESol (pieT K m) (pieA A Aᵢ τ) B_op C_op x_pie (fun _ => 0)
      (fun r => C_op (x_pie r)) := by
    refine ⟨fun T_end hTend => ?_, fun a b ha hab => ?_, fun _ _ => rfl⟩
    · simpa only [Pi.zero_apply, map_zero, add_zero] using hpie.1 T_end hTend
    · simpa only [Pi.zero_apply, map_zero, add_zero] using hpie.2.1 a b ha hab
  have hT_bound := hbound x_pie (fun r => C_op (x_pie r)) hpie' t ht
  have hx_le_T : ‖x t‖ ≤ ‖pieT K m (x_pie t)‖ := by
    have h1 := pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
      hsol.2.2.2.1 t ht
    have hxt : x_pie t = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht := by
      simp [x_pie, ht]
    have hfst : (pieT K m (x_pie t)).ofLp.1 = x t := by rw [hxt]; exact h1.1
    have hsq : ‖x t‖ ^ 2 ≤ ‖pieT K m (x_pie t)‖ ^ 2 := by
      rw [← hfst, norm_rl2_sq]
      linarith [sq_nonneg ‖(pieT K m (x_pie t)).ofLp.2‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT0_bound : ‖pieT K m (x_pie 0)‖ ≤ (1 + (K : ℝ)) * historyLInfNorm τ_max x₀ := by
    have hx0_state : x_pie 0 =
        ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 0 le_rfl := by
      simp [x_pie]
    have hT0 := pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
      hsol.2.2.2.1 0 le_rfl
    rw [← hx0_state] at hT0
    have hH_nn : 0 ≤ historyLInfNorm τ_max x₀ :=
      le_trans (norm_nonneg _)
        (norm_le_historyLInfNorm hτ_max hsol.1 ⟨neg_nonpos.mpr hτ_max, le_rfl⟩)
    have hfst_norm : ‖(pieT K m (x_pie 0)).ofLp.1‖ ≤ historyLInfNorm τ_max x₀ := by
      rw [hT0.1, (hsol.2.1 0 ⟨neg_nonpos.mpr hτ_max, le_rfl⟩).1]
      exact norm_le_historyLInfNorm hτ_max hsol.1 ⟨neg_nonpos.mpr hτ_max, le_rfl⟩
    have hsnd_sq : ‖(pieT K m (x_pie 0)).ofLp.2‖ ^ 2 ≤
        (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 := by
      have hae_norm_sq :
          (fun s : ℝ => ‖((pieT K m (x_pie 0)).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) s‖ ^ 2) =ᵐ[unitMeasure]
          fun s : ℝ => ∑ k : Fin K, ‖x₀ (s * τ k)‖ ^ 2 := by
        filter_upwards [hT0.2, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
        rw [hs, EuclideanSpace.norm_sq_eq]
        have hsum1 : (∑ idx : Fin (m * K),
            ‖(WithLp.toLp 2 fun idx : Fin (m * K) =>
              let rk := finProdFinEquiv.symm idx
              (x (0 + s * τ rk.2)).ofLp rk.1).ofLp idx‖ ^ 2) =
            ∑ k : Fin K, ∑ j : Fin m, ‖(x (s * τ k)).ofLp j‖ ^ 2 := by
          rw [← Equiv.sum_comp finProdFinEquiv
              (fun idx : Fin (m * K) =>
                ‖(WithLp.toLp 2 fun idx : Fin (m * K) =>
                  let rk := finProdFinEquiv.symm idx
                  (x (0 + s * τ rk.2)).ofLp rk.1).ofLp idx‖ ^ 2),
            Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          simp [zero_add]
        rw [hsum1]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmem : s * τ k ∈ Set.Icc (-τ_max) 0 :=
          ⟨by nlinarith [hsIcc.1, hsIcc.2, hτ_pos k, hτ_le k],
            mul_nonpos_of_nonpos_of_nonneg hsIcc.2 (hτ_pos k).le⟩
        rw [(hsol.2.1 (s * τ k) hmem).1, EuclideanSpace.norm_sq_eq]
      have hL2_sq : ‖(pieT K m (x_pie 0)).ofLp.2‖ ^ 2 =
          ∫ s, ‖((pieT K m (x_pie 0)).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) s‖ ^ 2 ∂unitMeasure := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq]
      rw [hL2_sq, integral_congr_ae hae_norm_sq]
      have hpt_le : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
          (∑ k : Fin K, ‖x₀ (s * τ k)‖ ^ 2) ≤ (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 := by
        intro s hs
        calc ∑ k : Fin K, ‖x₀ (s * τ k)‖ ^ 2
            ≤ ∑ _k : Fin K, (historyLInfNorm τ_max x₀) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hmem : s * τ k ∈ Set.Icc (-τ_max) 0 :=
                ⟨by nlinarith [hs.1, hs.2, hτ_pos k, hτ_le k],
                  mul_nonpos_of_nonpos_of_nonneg hs.2 (hτ_pos k).le⟩
              have hle := norm_le_historyLInfNorm hτ_max hsol.1 hmem
              exact sq_le_sq' (by linarith [norm_nonneg (x₀ (s * τ k))]) hle
          _ = (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 := by simp
      have hint_sum : Integrable (fun s : ℝ => ∑ k : Fin K, ‖x₀ (s * τ k)‖ ^ 2) unitMeasure := by
        have hmem_L2 : MemLp (fun s : ℝ => ((pieT K m (x_pie 0)).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) s) 2 unitMeasure := Lp.memLp _
        have hint_n := (memLp_two_iff_integrable_sq_norm hmem_L2.aestronglyMeasurable).mp hmem_L2
        exact hint_n.congr hae_norm_sq
      have hint_const : Integrable (fun _ : ℝ => (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2)
          unitMeasure := integrable_const _
      calc (∫ s, ∑ k : Fin K, ‖x₀ (s * τ k)‖ ^ 2 ∂unitMeasure)
          ≤ ∫ _s, (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 ∂unitMeasure := by
            refine integral_mono_ae hint_sum hint_const ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact hpt_le s hs
        _ = (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real_def, unitMeasure_def, unitIntervalNeg_def,
              Measure.restrict_apply_univ, Real.volume_Icc]
            norm_num
    have hT0_sq : ‖pieT K m (x_pie 0)‖ ^ 2 ≤ ((1 + (K : ℝ)) * historyLInfNorm τ_max x₀) ^ 2 := by
      rw [norm_rl2_sq]
      have h1 : ‖(pieT K m (x_pie 0)).ofLp.1‖ ^ 2 ≤ (historyLInfNorm τ_max x₀) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (pieT K m (x_pie 0)).ofLp.1]) hfst_norm
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1K : 1 + (K : ℝ) ≤ (1 + (K : ℝ)) ^ 2 := by nlinarith
      calc ‖(pieT K m (x_pie 0)).ofLp.1‖ ^ 2 + ‖(pieT K m (x_pie 0)).ofLp.2‖ ^ 2
          ≤ (historyLInfNorm τ_max x₀) ^ 2 + (K : ℝ) * (historyLInfNorm τ_max x₀) ^ 2 :=
            add_le_add h1 hsnd_sq
        _ = (1 + (K : ℝ)) * (historyLInfNorm τ_max x₀) ^ 2 := by ring
        _ ≤ (1 + (K : ℝ)) ^ 2 * (historyLInfNorm τ_max x₀) ^ 2 :=
            mul_le_mul_of_nonneg_right h1K (sq_nonneg _)
        _ = ((1 + (K : ℝ)) * historyLInfNorm τ_max x₀) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hH_nn)).mp hT0_sq
  calc ‖x t‖ ≤ ‖pieT K m (x_pie t)‖ := hx_le_T
    _ ≤ M * ‖pieT K m (x_pie 0)‖ * Real.exp (-α * t) := hT_bound
    _ ≤ M * ((1 + (K : ℝ)) * historyLInfNorm τ_max x₀) * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT0_bound hM.le) (Real.exp_pos _).le
    _ = M * (1 + (K : ℝ)) * historyLInfNorm τ_max x₀ * Real.exp (-α * t) := by ring

end

end Papers.arxiv_2605_16631
