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

public import Papers.arxiv_2605_16631.SOFStabilization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Uncorrected Source Statements (ERRATA)

Machine-checked counterexamples on genuine carriers under the paper's standing assumptions for
the three mathematical errata documented in `README.md#formalization-notes` for Braghini,
Tognetti, and Peet (`arXiv:2605.16631v1`):

1. **Lemma 3 (`\label{LemPIEDDE}`, Section 4.2)** (`lem3_forward_unscaled_counterexample` and
   `lem3_converse_multidelay_counterexample`):
   - Forward map omission of the delay scaling $\tau_i$ in
     $\partial_s x(t + s\tau_i) = \tau_i \dot{x}(t + s\tau_i)$ fails Equation (5) whenever
     $\tau_i \neq 1$, even for compactly supported $u \in L_2[0, \infty)$.
   - Converse map omission of channel-overlap compatibility for $K > 1$ fails both for the
     paper's literal formula $x_0(r) = \phi_K(0, r/\tau_K)$ and for any DDE initial history
     matching both the trajectory and initial delay channels.
2. **Lemma 8 (`\label{stage1}`, Section 4.3)** (`lem8_singular_T_counterexample`):
   - Without invertibility / regularity hypotheses on $\mathcal{T} \in \Pi_{n,n}^{m,m}$,
     satisfying Equation (9) does not imply exponential stability of the primal PIE.
3. **Definition 9 (`\label{def:anihilator}`, Section 5.1)**
   (`literal_def9_right_annihilator_trivial`, `sof_V_S_fails_literal_def9`,
   `sof_U_R_fails_literal_def9`):
   - Placing coercivity $\mathcal{R}^*\mathcal{R} \succcurlyeq \epsilon I$ on the outer
     operator $\mathcal{R}$ rather than the annihilator $\mathcal{S}$ forces every right
     annihilator $\mathcal{S}$ to vanish identically and excludes both $\mathcal{S}$ of
     $\mathcal{V}$ and $\mathcal{R}$ of $\mathcal{U}$ in Theorem 11 whenever $m > 0$.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{LemPIEDDE}` (Lemma 3), `\label{stage1}` (Lemma 8),
  `\label{def:anihilator}` (Definition 9), and `\label{stage2}` (Theorem 11).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial Topology

public section

/-- Constant $1$ function on $[-1, 0]$ used for the Lemma 3 forward counterexample. -/
@[expose] noncomputable def err1aBotFun : ℝ → EuclideanSpace ℝ (Fin (1 * 1)) :=
  fun _ => WithLp.toLp 2 ![1]

/-- $L_2$ element equal almost everywhere to `err1aBotFun` on `unitMeasure`. -/
@[expose] noncomputable def err1aBotLp : L2Vec (1 * 1) :=
  (memLp_const (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin (1 * 1)))).toLp err1aBotFun

/-- Shifted step-derivative function $s \mapsto \dot{x}(t + 2s)$ on $[-1, 0]$. -/
@[expose] noncomputable def err1aBotFunAt (t s : ℝ) : EuclideanSpace ℝ (Fin (1 * 1)) :=
  WithLp.toLp 2 ![if t + s * 2 ≤ 2 then 1 else 0]

end

private lemma err1aBotLp_ae :
    (err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) =ᵐ[unitMeasure] err1aBotFun :=
  (memLp_const _).coeFn_toLp

private lemma memLp_err1aBotFunAt (t : ℝ) : MemLp (err1aBotFunAt t) 2 unitMeasure := by
  let S : Set ℝ := {s : ℝ | t + s * 2 ≤ 2}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.add (measurable_id.mul_const 2)) measurable_const
  let c : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 ![1]
  have hind : MemLp (S.indicator (fun _ => c)) 2 unitMeasure :=
    (memLp_const c).indicator hS.nullMeasurableSet
  refine hind.ae_eq (ae_of_all _ fun s => ?_)
  by_cases hs : t + s * 2 ≤ 2
  · have hmem : s ∈ S := hs
    simp [Set.indicator_of_mem hmem, err1aBotFunAt, c, hs]
  · have hnmem : s ∉ S := hs
    rw [Set.indicator_of_notMem hnmem]
    ext idx
    fin_cases idx
    simp [err1aBotFunAt, hs]

private lemma unitMeasure_univ_real : unitMeasure.real Set.univ = 1 := by
  rw [Measure.real_def, unitMeasure_def, unitIntervalNeg_def, Measure.restrict_apply_univ,
    Real.volume_Icc]
  norm_num

public section

/-- $L_2$ element representing the unscaled delayed derivative $s \mapsto \dot{x}(t + 2s)$. -/
noncomputable def err1aLitBot (t : ℝ) : L2Vec (1 * 1) :=
  (memLp_err1aBotFunAt t).toLp (err1aBotFunAt t)

end

private lemma err1aLitBot_eq_of_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    err1aLitBot t = err1aBotLp := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_err1aBotFunAt t).coeFn_toLp, err1aBotLp_ae,
    ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hsIcc
  dsimp only [err1aLitBot]
  rw [hs1, hs2]
  ext i
  fin_cases i
  have hle : t + s * 2 ≤ 2 := by linarith [ht.2, hsIcc.2]
  simp [err1aBotFunAt, err1aBotFun, hle]

public section

/-! ### Erratum 1a: Forward DDE–PIE Map Scaling Error in Lemma 3 -/

/-- Counterexample to the literal forward formula of Lemma 3: for
$K = m = n_u = n_y = 1$, $A = A_1 = C = C_1 = [0]$, $B = [1]$, $\tau_1 = 2$, and compactly
supported step input $u(t) = \mathbf{1}_{(-\infty, 2]}(t) \in L_2[0, \infty)$, the trajectory
$x(t) = \min(t, 2)$ ($y \equiv 0$) satisfies `IsDDESol`, yet the unscaled state
$\mathbf{x}_{\mathrm{lit}}(t) = (x(t), s \mapsto \dot{x}(t + s\tau_1))$ equals $(t, 1)$ on
$t \in [0, 1]$ and fails `IsPIESol` because $\mathcal{T}\mathbf{x}_{\mathrm{lit}}(1) -
\mathcal{T}\mathbf{x}_{\mathrm{lit}}(0) \neq \int_0^1 (\mathcal{A}\mathbf{x}_{\mathrm{lit}}(r) +
\mathcal{B}u(r))\,dr$ ($1 \neq 1/2$ in the distributed inner product). -/
theorem lem3_forward_unscaled_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Aᵢ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := ![0]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cᵢ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := ![0]
    let τ : Fin 1 → ℝ := ![2]
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t => if t ≤ 2 then WithLp.toLp 2 ![t] else WithLp.toLp 2 ![2]
    let dx : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t => if t ≤ 2 then WithLp.toLp 2 ![1] else 0
    let u : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t => if t ≤ 2 then WithLp.toLp 2 ![1] else 0
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let x_lit : ℝ → RL2 1 (1 * 1) := fun t => mkRL2 (x t) (err1aLitBot t)
    MemLp u 2 (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      IsDDESol A Aᵢ B C Cᵢ τ 2 x dx x dx u y ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ s ∂unitMeasure,
        ((x_lit t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s =
          WithLp.toLp 2 fun idx : Fin (1 * 1) =>
            let rk := finProdFinEquiv.symm idx
            (dx (t + s * τ rk.2)).ofLp rk.1) ∧
      ¬ IsPIESol (pieT 1 1) (pieA A Aᵢ τ) (pieB 1 B) (pieC C Cᵢ) x_lit u y := by
  intro A Aᵢ B C Cᵢ τ x dx u y x_lit
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hu_mem : MemLp u 2 (MeasureTheory.volume.restrict (Set.Ici 0)) := by
    have hind : MemLp (Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => e1)) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (memLp_const e1)
    have hind_ici : MemLp (Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => e1)) 2
        (volume.restrict (Set.Ici 0)) := hind.mono_measure Measure.restrict_le_self
    refine hind_ici.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    by_cases ht2 : t ≤ 2
    · have hmem : t ∈ Set.Icc (0 : ℝ) 2 := ⟨ht, ht2⟩
      simp [Set.indicator_of_mem hmem, u, e1, ht2]
    · have hnot : t ∉ Set.Icc (0 : ℝ) 2 := fun h => ht2 h.2
      simp [hnot, u, ht2]
  have hdx_mem_Icc : ∀ a b : ℝ, MemLp dx 2 (volume.restrict (Set.Icc a b)) := by
    intro a b
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hIic : NullMeasurableSet (Set.Iic (2 : ℝ)) (volume.restrict (Set.Icc a b)) :=
      (measurableSet_Iic : MeasurableSet (Set.Iic (2 : ℝ))).nullMeasurableSet
    have hind : MemLp ((Set.Iic (2 : ℝ)).indicator (fun _ => e1)) 2
        (volume.restrict (Set.Icc a b)) :=
      (memLp_const e1).indicator hIic
    refine hind.ae_eq (ae_of_all _ fun r => ?_)
    by_cases hr2 : r ≤ 2
    · simp [dx, e1, hr2]
    · have hnmem : r ∉ Set.Iic (2 : ℝ) := hr2
      simp [hnmem, dx, hr2]
  have hdx_int_all : ∀ a b : ℝ, a ≤ b → IntervalIntegrable dx volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((hdx_mem_Icc a b).integrable one_le_two).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hftc_le2 : ∀ p q : ℝ, p ≤ q → q ≤ 2 → ∫ r in p..q, dx r = x q - x p := by
    intro p q hpq hq2
    have hcongr : ∫ r in p..q, dx r = ∫ _r in p..q, e1 := by
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hr2 : r ≤ 2 := le_trans hr.2 hq2
      simp [dx, e1, hr2]
    rw [hcongr, intervalIntegral.integral_const]
    ext i; fin_cases i
    simp only [x, le_trans hpq hq2, hq2, ↓reduceIte, e1, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_fin_one]
    ring
  have hftc_ge2 : ∀ p q : ℝ, 2 ≤ p → p ≤ q → ∫ r in p..q, dx r = x q - x p := by
    intro p q hp2 hpq
    have hcongr : ∫ r in p..q, dx r = ∫ _r in p..q, (0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hnr : ¬ r ≤ 2 := not_le.mpr (lt_of_le_of_lt hp2 hr.1)
      simp [dx, hnr]
    rw [hcongr, intervalIntegral.integral_zero]
    ext i; fin_cases i
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt
    · rcases eq_or_lt_of_le hpq with rfl | hq_gt
      · simp
      · simp [x, not_le.mpr hq_gt]
    · have hq_gt : 2 < q := lt_of_lt_of_le hp_gt hpq
      simp [x, not_le.mpr hp_gt, not_le.mpr hq_gt]
  have hftc : ∀ a b : ℝ, a ≤ b → ∫ r in a..b, dx r = x b - x a := by
    intro a b hab
    rcases le_total b 2 with hb2 | hb2
    · exact hftc_le2 a b hab hb2
    · rcases le_total 2 a with ha2 | ha2
      · exact hftc_ge2 a b ha2 hab
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hdx_int_all a 2 ha2) (hdx_int_all 2 b hb2)
        rw [← hsplit, hftc_le2 a 2 ha2 le_rfl, hftc_ge2 2 b le_rfl hb2]
        abel
  have hDDE : IsDDESol A Aᵢ B C Cᵢ τ 2 x dx x dx u y := by
    refine ⟨⟨hdx_mem_Icc (-2) 0, fun a b _ hab _ => hftc a b hab⟩,
      fun _ _ => ⟨rfl, rfl⟩, fun T _ => hdx_mem_Icc (-2) T,
      fun a b _ hab => hftc a b hab, ?_, ?_⟩
    · intro t _
      have hA0 : (Matrix.toEuclideanLin A) (x t) = 0 := by dsimp only [A]; simp
      have hAi0 : (∑ i : Fin 1, (Matrix.toEuclideanLin (Aᵢ i)) (x (t - τ i))) = 0 := by
        rw [Fin.sum_univ_one]
        dsimp only [Aᵢ]
        simp
      rw [hA0, hAi0, zero_add, zero_add]
      ext i; fin_cases i
      change (dx t).ofLp 0 = ∑ j : Fin 1, B 0 j * (u t).ofLp j
      by_cases ht2 : t ≤ 2 <;> simp [dx, u, ht2, B]
    · intro t _
      ext i; fin_cases i
      simp [y, C, Cᵢ]
  have hlit_ae : ∀ t : ℝ, 0 ≤ t → ∀ᵐ s ∂unitMeasure,
      ((x_lit t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s =
        WithLp.toLp 2 fun idx : Fin (1 * 1) =>
          let rk := finProdFinEquiv.symm idx
          (dx (t + s * τ rk.2)).ofLp rk.1 := by
    intro t _
    filter_upwards [(memLp_err1aBotFunAt t).coeFn_toLp] with s hs
    dsimp only [x_lit, err1aLitBot]
    rw [mkRL2_snd, hs]
    ext idx
    fin_cases idx
    dsimp only [err1aBotFunAt, dx, τ]
    simp only [Fin.fin_one_eq_zero, Matrix.cons_val_fin_one]
    split_ifs <;> simp
  refine ⟨hu_mem, hDDE, hlit_ae, fun hPIE => ?_⟩
  let probe : RL2 1 (1 * 1) := mkRL2 0 err1aBotLp
  let probeCLM : RL2 1 (1 * 1) →L[ℝ] ℝ := innerSL ℝ probe
  have hftc_pie := hPIE.2.1 0 1 le_rfl zero_le_one
  have hprobe_eq := congrArg probeCLM hftc_pie
  have hg_int : IntervalIntegrable
      (fun r => pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((hPIE.1 1 zero_le_one).integrable one_le_two).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hcomm := probeCLM.intervalIntegral_comp_comm hg_int
  have hpt_rhs : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      probeCLM (pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r)) = (1 / 2 : ℝ) := by
    intro r hr
    have hlit_r : err1aLitBot r = err1aBotLp := err1aLitBot_eq_of_Icc hr
    have hu_r : u r = e1 := by simp [u, e1, show r ≤ 2 by linarith [hr.2]]
    change ⟪probe, pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r)⟫_ℝ = 1 / 2
    rw [inner_rl2_eq, mkRL2_fst, inner_zero_left, zero_add, MeasureTheory.L2.inner_def]
    dsimp only [probe]
    rw [mkRL2_snd]
    have hbot_add : (pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r)).ofLp.2 =
        (pieA A Aᵢ τ (x_lit r)).ofLp.2 + (pieB 1 B (u r)).ofLp.2 := rfl
    have hae : (fun s => ⟪(err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
        (((pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r)).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s)⟫_ℝ) =ᵐ[unitMeasure]
        fun _ => (1 / 2 : ℝ) := by
      have hadd_ae := Lp.coeFn_add (pieA A Aᵢ τ (x_lit r)).ofLp.2 (pieB 1 B (u r)).ofLp.2
      filter_upwards [err1aBotLp_ae, hadd_ae,
        FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) (x_lit r),
        FourPIParams.toCLM_apply_snd_ae (pieBParams 1 B) (rl2ZeroEquiv 1 (u r))] with
        s hs1 hsadd hsA hsB
      rw [hbot_add, hsadd, Pi.add_apply]
      change ⟪(err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
          (((pieAParams A Aᵢ τ).toCLM (x_lit r)).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s +
          (((pieBParams 1 B).toCLM (rl2ZeroEquiv 1 (u r))).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ = 1 / 2
      rw [hs1, hsA, hsB, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        pieAParams_def, pieBParams_def]
      simp only [err1aBotFun, x_lit, hlit_r, hu_r, τ, PiLp.add_apply, WithLp.ofLp_toLp,
        Fin.sum_univ_one, Fin.fin_one_eq_zero, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
        zero_add, ↓reduceIte, Polynomial.eval_C, evalPoly2_zero,
        MeasureTheory.integral_zero, mkRL2_snd, Matrix.cons_val_fin_one]
      have hae_bot : ((err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = 1 := by
        rw [hs1]; rfl
      rw [hae_bot]
      norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, unitMeasure_univ_real, one_mul]
  have hlhs_val : probeCLM (∫ r in (0 : ℝ)..1, (pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r))) =
      (1 / 2 : ℝ) := by
    rw [← hcomm]
    have hcongr : (∫ r in (0 : ℝ)..1, probeCLM (pieA A Aᵢ τ (x_lit r) + pieB 1 B (u r))) =
        ∫ _r in (0 : ℝ)..1, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      exact hpt_rhs r hr
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  let dir : RL2 1 (1 * 1) := mkRL2 e1 0
  have hdiff_eq : x_lit 1 - x_lit 0 = dir := by
    refine rl2_ext ?_ ?_
    · dsimp only [x_lit, dir]
      rw [WithLp.ofLp_sub, Prod.fst_sub, mkRL2_fst, mkRL2_fst, mkRL2_fst]
      ext i; fin_cases i
      simp [x, e1]
    · have h0 : err1aLitBot 0 = err1aBotLp := err1aLitBot_eq_of_Icc ⟨le_rfl, zero_le_one⟩
      have h1 : err1aLitBot 1 = err1aBotLp := err1aLitBot_eq_of_Icc ⟨zero_le_one, le_rfl⟩
      dsimp only [x_lit, dir]
      rw [WithLp.ofLp_sub, Prod.snd_sub, mkRL2_snd, mkRL2_snd, mkRL2_snd, h0, h1, sub_self]
  have hrhs_val : probeCLM (pieT 1 1 (x_lit 1) - pieT 1 1 (x_lit 0)) = 1 := by
    rw [← map_sub, hdiff_eq]
    change ⟪probe, pieT 1 1 dir⟫_ℝ = 1
    rw [inner_rl2_eq, mkRL2_fst, inner_zero_left, zero_add, MeasureTheory.L2.inner_def]
    dsimp only [probe]
    rw [mkRL2_snd]
    have h0_vol : ∀ᵐ θ ∂volume, θ ∈ Set.Icc (-1 : ℝ) 0 →
        ((0 : L2Vec (1 * 1)) : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ = 0 :=
      (ae_restrict_iff' measurableSet_Icc).mp
        (Lp.coeFn_zero (EuclideanSpace ℝ (Fin (1 * 1))) 2 unitMeasure)
    have hae : (fun s => ⟪(err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
        ((pieT 1 1 dir).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ) =ᵐ[unitMeasure]
        fun _ => (1 : ℝ) := by
      filter_upwards [err1aBotLp_ae, FourPIParams.toCLM_apply_snd_ae (pieTParams 1 1) dir,
        ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hsIcc
      change ⟪(err1aBotLp : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
          (((pieTParams 1 1).toCLM dir).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ = 1
      rw [hs1, hs2, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        pieTParams_def]
      simp only [err1aBotFun, dir, e1, mkRL2_fst, mkRL2_snd, WithLp.ofLp_toLp,
        Fin.sum_univ_one, Fin.fin_one_eq_zero, ↓reduceIte, Polynomial.eval_one, one_mul,
        Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero, add_zero,
        evalPoly2_zero, MeasureTheory.integral_zero, Matrix.cons_val_fin_one]
      have hint0 : (∫ θ in Set.Ioc s 0, evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ *
          ((0 : L2Vec (1 * 1)) : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ 0) = 0 := by
        have hsub : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
          Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hsIcc.1)
        have hcon : (fun θ => evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ *
            ((0 : L2Vec (1 * 1)) : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ 0) =ᵐ[
              volume.restrict (Set.Ioc s 0)]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_of_ae h0_vol, ae_restrict_mem measurableSet_Ioc] with
            θ hθ hθIoc
          rw [hθ (hsub hθIoc), PiLp.zero_apply, mul_zero]
        rw [integral_congr_ae hcon, integral_zero]
      rw [hint0]
      norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, unitMeasure_univ_real, one_mul]
  rw [hlhs_val, hrhs_val] at hprobe_eq
  norm_num at hprobe_eq

/-! ### Erratum 1b: Converse DDE–PIE Compatibility Counterexample ($K = 2$) -/

/-- Piecewise derivative function $r \mapsto 2r \mathbf{1}_{r \le 0}$ for Erratum 1b. -/
@[expose] noncomputable def err1bDpsi (r : ℝ) : ℝ :=
  if r ≤ 0 then 2 * r else 0

/-- Spatial vector field in $\mathbb{R}^{1 \times 2}$ with zero channel 1 and shifted channel 2. -/
@[expose] noncomputable def err1bVecFun (t s : ℝ) : EuclideanSpace ℝ (Fin (1 * 2)) :=
  WithLp.toLp 2 fun idx => if (finProdFinEquiv.symm idx).2 = 0 then 0 else err1bDpsi (s + t / 2)

end

private noncomputable def err1bPsi (r : ℝ) : ℝ :=
  if r ≤ 0 then r ^ 2 else 0

private lemma err1bPsi_quad_bound (a b : ℝ) :
    |err1bPsi b - err1bPsi a - err1bDpsi a * (b - a)| ≤ (b - a) ^ 2 := by
  dsimp only [err1bPsi, err1bDpsi]
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · simp only [ha, hb, ↓reduceIte]
    have hdiff : b ^ 2 - a ^ 2 - 2 * a * (b - a) = (b - a) ^ 2 := by ring
    rw [hdiff, abs_of_nonneg (sq_nonneg _)]
  · have hb_pos : 0 < b := lt_of_not_ge hb
    simp only [ha, hb, ↓reduceIte]
    have hnonneg : 0 ≤ -(a ^ 2) - 2 * a * (b - a) := by nlinarith
    have hdiff : 0 - a ^ 2 - 2 * a * (b - a) = -(a ^ 2) - 2 * a * (b - a) := by ring
    rw [hdiff, abs_of_nonneg hnonneg]
    nlinarith [sq_nonneg b]
  · have ha_pos : 0 < a := lt_of_not_ge ha
    simp only [ha, hb, ↓reduceIte]
    have hdiff : b ^ 2 - 0 - 0 * (b - a) = b ^ 2 := by ring
    rw [hdiff, abs_of_nonneg (sq_nonneg b)]
    nlinarith
  · simp only [ha, hb, ↓reduceIte, sub_zero, zero_mul, abs_zero]
    exact sq_nonneg _

private lemma err1bDpsi_lipschitz (y r : ℝ) : |err1bDpsi y - err1bDpsi r| ≤ 2 * |y - r| := by
  dsimp only [err1bDpsi]
  by_cases hy0 : y ≤ 0 <;> by_cases hr0 : r ≤ 0
  · simp only [hy0, hr0, ↓reduceIte]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp only [hy0, hr0, ↓reduceIte, sub_zero]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp only [hy0, hr0, ↓reduceIte, zero_sub, abs_neg]
    rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
    linarith
  · simp only [hy0, hr0, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

private lemma err1bDpsi_continuous : Continuous err1bDpsi := by
  rw [Metric.continuous_iff]
  intro r ε hε
  refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  linarith [err1bDpsi_lipschitz y r]

private lemma memLp_err1bVecFun (t : ℝ) : MemLp (err1bVecFun t) 2 unitMeasure := by
  have hcont : Continuous (err1bVecFun t) := by
    rw [continuous_iff_continuousAt]
    intro s
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (1 * 2) => ℝ)).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro idx
    by_cases h0 : (finProdFinEquiv.symm idx).2 = 0
    · simp [h0, continuousAt_const]
    · simp only [h0, ↓reduceIte]
      exact (err1bDpsi_continuous.comp (continuous_id.add continuous_const)).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hM s hs

public section

/-- PIE trajectory for the $K = 2$ multi-delay converse counterexample. -/
noncomputable def err1bPieState (t : ℝ) : RL2 1 (1 * 2) :=
  mkRL2 0 ((memLp_err1bVecFun t).toLp (err1bVecFun t))

/-- First component of `err1bPieState` vanishes identically. -/
theorem err1bPieState_fst (t : ℝ) : (err1bPieState t).ofLp.1 = 0 := by rfl

/-- Distributed component of `err1bPieState` agrees almost everywhere with `err1bVecFun t`. -/
theorem err1bPieState_snd_ae (t : ℝ) :
    ((err1bPieState t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) =ᵐ[unitMeasure]
      err1bVecFun t :=
  (memLp_err1bVecFun t).coeFn_toLp

end

private lemma err1bPsi_deriv (r : ℝ) : HasDerivAt err1bPsi (err1bDpsi r) r := by
  rw [hasDerivAt_iff_tendsto]
  have htend : Tendsto (fun y : ℝ => |y - r|) (nhds r) (nhds 0) := by
    have hcont : Continuous (fun y : ℝ => |y - r|) :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    simpa [sub_self] using hcont.tendsto r
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (Filter.Eventually.of_forall fun y => ?_) htend
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (y - r)]
  by_cases hy : y = r
  · subst hy; simp
  · have hy0 : 0 < |y - r| := abs_pos.mpr (sub_ne_zero.mpr hy)
    rw [inv_mul_le_iff₀ hy0, ← sq, sq_abs]
    exact err1bPsi_quad_bound r y

private lemma err1b_integral_dpsi (s t : ℝ) (ht : 0 ≤ t) :
    (∫ θ in s..0, err1bDpsi (θ + t / 2)) = -err1bPsi (s + t / 2) := by
  have hint : IntervalIntegrable (fun θ => err1bDpsi (θ + t / 2)) volume s 0 :=
    (err1bDpsi_continuous.comp (continuous_id.add continuous_const)).intervalIntegrable s 0
  have hder : ∀ θ ∈ Set.uIcc s 0,
      HasDerivAt (fun u => err1bPsi (u + t / 2)) (err1bDpsi (θ + t / 2)) θ := fun θ _ => by
    rw [hasDerivAt_iff_tendsto]
    have htend : Tendsto (fun u : ℝ => |u - θ|) (nhds θ) (nhds 0) := by
      have hcont : Continuous (fun u : ℝ => |u - θ|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      simpa [sub_self] using hcont.tendsto θ
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ =>
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      (Filter.Eventually.of_forall fun u => ?_) htend
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (u - θ)]
    by_cases hu : u = θ
    · subst hu; simp
    · have hu0 : 0 < |u - θ| := abs_pos.mpr (sub_ne_zero.mpr hu)
      rw [inv_mul_le_iff₀ hu0, ← sq, sq_abs]
      have hqb := err1bPsi_quad_bound (θ + t / 2) (u + t / 2)
      rwa [show (u + t / 2) - (θ + t / 2) = u - θ by ring] at hqb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  by_cases h0 : 0 + t / 2 ≤ 0
  · have ht_zero : t = 0 := by linarith
    subst ht_zero
    simp [err1bPsi]
  · have ht0 : err1bPsi (0 + t / 2) = 0 := by
      dsimp only [err1bPsi]
      rw [ite_eq_right]
      intro hle
      linarith
    rw [ht0, zero_sub]

private lemma err1b_pieT_snd_ae (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ s ∂unitMeasure,
      (((pieT 2 1 (err1bPieState t)).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s) =
        WithLp.toLp 2 fun idx : Fin (1 * 2) =>
          if (finProdFinEquiv.symm idx).2 = 0 then 0 else err1bPsi (s + t / 2) := by
  have h1 := FourPIParams.toCLM_apply_snd_ae (pieTParams 2 1) (err1bPieState t)
  have h2 := (memLp_err1bVecFun t).coeFn_toLp
  have h2_vol : ∀ᵐ θ ∂volume, θ ∈ Set.Icc (-1 : ℝ) 0 →
      (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ) = err1bVecFun t θ :=
    (ae_restrict_iff' measurableSet_Icc).mp h2
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
  change (((pieTParams 2 1).toCLM (err1bPieState t)).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s = _
  rw [hs, pieTParams_def]
  ext idx
  simp only [err1bPieState, mkRL2_fst, mkRL2_snd,
    Pi.zero_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, Polynomial.eval_zero,
    zero_mul, evalPoly2_zero, MeasureTheory.integral_zero, zero_add, add_zero]
  have hterm : ∀ idx₂ : Fin (1 * 2),
      (∫ θ in Set.Ioc s 0, evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0)
        s θ * (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
          ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ idx₂)) =
      if idx = idx₂ then -(∫ θ in s..0, (err1bVecFun t θ).ofLp idx) else 0 := by
    intro idx₂
    by_cases heq : idx = idx₂
    · subst heq
      simp only [↓reduceIte]
      have hcongr : (fun θ => evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ *
          (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ idx)) =ᵐ[volume.restrict (Set.Ioc s 0)]
          fun θ => -(err1bVecFun t θ).ofLp idx := by
        have hsub : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
          Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hsIcc.1)
        filter_upwards [ae_restrict_of_ae h2_vol, ae_restrict_mem measurableSet_Ioc] with
          θ hθ hθIoc
        have heval : evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ = -1 := by
          change ((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C s)).eval θ = -1
          simp
        rw [heval, hθ (hsub hθIoc)]
        change -1 * (err1bVecFun t θ).ofLp idx = -(err1bVecFun t θ).ofLp idx
        ring
      rw [integral_congr_ae hcongr, integral_neg, intervalIntegral.integral_of_le hsIcc.2]
    · simp only [heq, ↓reduceIte, evalPoly2_zero, zero_mul, integral_zero]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h0 : (finProdFinEquiv.symm idx).2 = 0
  · simp [err1bVecFun, h0]
  · simp only [err1bVecFun, h0, ↓reduceIte, WithLp.ofLp_toLp]
    rw [err1b_integral_dpsi s t ht, neg_neg]

private lemma err1b_pieChannelFun_0 (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    pieChannelFun (err1bPieState 0) 0 s = 0 := by
  ext j
  rw [pieChannelFun_apply, intervalIntegral.integral_of_le hs.2]
  have h2 := (memLp_err1bVecFun 0).coeFn_toLp
  have h2_vol := (ae_restrict_iff' measurableSet_Icc).mp h2
  have hsub : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1)
  have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc s 0),
      (((err1bPieState 0).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ (finProdFinEquiv (j, 0))) = 0 := by
    filter_upwards [ae_restrict_of_ae h2_vol, ae_restrict_mem measurableSet_Ioc] with θ hθ hmem
    change (((memLp_err1bVecFun 0).toLp (err1bVecFun 0) :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ).ofLp (finProdFinEquiv (j, 0)) = 0
    rw [hθ (hsub hmem)]
    simp [err1bVecFun]
  rw [integral_congr_ae hae, integral_zero, err1bPieState_fst, PiLp.zero_apply, sub_zero]

private lemma err1b_pieChannelFun_1 (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    pieChannelFun (err1bPieState 0) 1 s = WithLp.toLp 2 ![s ^ 2] := by
  ext j
  rw [pieChannelFun_apply, intervalIntegral.integral_of_le hs.2]
  have h2 := (memLp_err1bVecFun 0).coeFn_toLp
  have h2_vol := (ae_restrict_iff' measurableSet_Icc).mp h2
  have hsub : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1)
  have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc s 0),
      (((err1bPieState 0).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ (finProdFinEquiv (j, 1))) = err1bDpsi θ := by
    filter_upwards [ae_restrict_of_ae h2_vol, ae_restrict_mem measurableSet_Ioc] with θ hθ hmem
    change (((memLp_err1bVecFun 0).toLp (err1bVecFun 0) :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ).ofLp (finProdFinEquiv (j, 1)) = err1bDpsi θ
    rw [hθ (hsub hmem)]
    simp [err1bVecFun]
  rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hs.2]
  have hint := err1b_integral_dpsi s 0 le_rfl
  simp only [zero_div, add_zero] at hint
  rw [hint, err1bPieState_fst, PiLp.zero_apply, zero_sub, neg_neg]
  fin_cases j
  simp [err1bPsi, hs.2]

private lemma err1b_pie_sol :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Aᵢ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![1], !![0]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cᵢ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 0]
    let τ : Fin 2 → ℝ := ![1, 2]
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    IsPIESol (pieT 2 1) (pieA A Aᵢ τ) (pieB 2 B) (pieC C Cᵢ) err1bPieState u y := by
  intro A Aᵢ B C Cᵢ τ u y
  let g : ℝ → RL2 1 (1 * 2) := fun t => pieA A Aᵢ τ (err1bPieState t) + pieB 2 B (u t)
  have hA_fst : ∀ t : ℝ, (g t).ofLp.1 = 0 := by
    intro t
    dsimp only [g]
    ext i; fin_cases i
    rw [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply]
    change (pieA A Aᵢ τ (err1bPieState t)).ofLp.1.ofLp 0 +
        (pieB 2 B (u t)).ofLp.1.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0
    rw [PiLp.zero_apply, pieA_def, pieB_def, ContinuousLinearMap.comp_apply,
      FourPIParams.toCLM_apply_fst, FourPIParams.toCLM_apply_fst, pieAParams_def, pieBParams_def]
    simp only [err1bPieState, mkRL2_fst, mkRL2_snd, B, Matrix.zero_apply, Pi.zero_apply,
      PiLp.zero_apply, Polynomial.eval_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, zero_add, add_zero, Polynomial.eval_C]
    apply Finset.sum_eq_zero
    intro idx _
    have hk : (finProdFinEquiv.symm idx).2 = 0 ∨ (finProdFinEquiv.symm idx).2 = 1 := by
      generalize (finProdFinEquiv.symm idx).2 = k
      fin_cases k <;> simp
    rcases hk with hk0 | hk1
    · have hae : (fun θ => -Aᵢ (finProdFinEquiv.symm idx).2 0
          (finProdFinEquiv.symm idx).1 *
          (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ idx)) =ᵐ[unitMeasure] fun _ => (0 : ℝ) := by
        filter_upwards [(memLp_err1bVecFun t).coeFn_toLp] with θ hθ
        change -Aᵢ _ _ _ * (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) θ).ofLp idx = 0
        rw [hθ]
        simp [err1bVecFun, hk0]
      rw [integral_congr_ae hae, integral_zero]
    · simp [hk1, Aᵢ]
  have hA_snd : ∀ t : ℝ, ∀ᵐ s ∂unitMeasure,
      (((g t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s) =
      WithLp.toLp 2 fun idx : Fin (1 * 2) =>
        if (finProdFinEquiv.symm idx).2 = 0 then 0 else (1 / 2 : ℝ) * err1bDpsi (s + t / 2) := by
    intro t
    have hadd := Lp.coeFn_add (pieA A Aᵢ τ (err1bPieState t)).ofLp.2 (pieB 2 B (u t)).ofLp.2
    have hA_ae := FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) (err1bPieState t)
    have hB_ae := FourPIParams.toCLM_apply_snd_ae (pieBParams 2 B) (rl2ZeroEquiv 1 (u t))
    have hvec := (memLp_err1bVecFun t).coeFn_toLp
    filter_upwards [hadd, hA_ae, hB_ae, hvec] with s hs_add hsA hsB hsvec
    change ((pieA A Aᵢ τ (err1bPieState t)).ofLp.2 +
        (pieB 2 B (u t)).ofLp.2 : L2Vec (1 * 2)) s = _
    rw [hs_add, Pi.add_apply]
    change (((pieAParams A Aᵢ τ).toCLM (err1bPieState t)).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s +
      (((pieBParams 2 B).toCLM (rl2ZeroEquiv 1 (u t))).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s = _
    rw [hsA, hsB, pieAParams_def, pieBParams_def]
    ext idx
    simp only [err1bPieState, mkRL2_fst, mkRL2_snd, PiLp.add_apply, Pi.zero_apply,
      Polynomial.eval_zero, zero_mul, Finset.sum_const_zero, zero_add, evalPoly2_zero,
      MeasureTheory.integral_zero, add_zero, u, rl2ZeroEquiv_apply, PiLp.zero_apply]
    rw [Finset.sum_eq_single idx (fun idx₂ _ hne => by simp [Ne.symm hne])
      (fun hi => absurd (Finset.mem_univ idx) hi)]
    simp only [↓reduceIte, Polynomial.eval_C]
    change (τ (finProdFinEquiv.symm idx).2)⁻¹ *
        (((memLp_err1bVecFun t).toLp (err1bVecFun t) :
          ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s).ofLp idx = _
    rw [hsvec]
    by_cases h0 : (finProdFinEquiv.symm idx).2 = 0
    · simp [err1bVecFun, h0]
    · have h1 : (finProdFinEquiv.symm idx).2 = 1 := by
        generalize hk : (finProdFinEquiv.symm idx).2 = k
        fin_cases k
        · exact absurd hk h0
        · rfl
      simp only [err1bVecFun, WithLp.ofLp_toLp, h1, τ, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_ne_zero, ↓reduceIte]
      norm_num
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε, hε, fun {q} hq => ?_⟩
    let E : RL2 1 (1 * 2) := g q - g t
    have hE_fst : E.ofLp.1 = 0 := by
      change (g q).ofLp.1 - (g t).ofLp.1 = 0
      rw [hA_fst q, hA_fst t, sub_self]
    have hE_snd_ae : ∀ᵐ s ∂unitMeasure,
        ‖((E.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ≤
          ((1 / 2 : ℝ) * |q - t|) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (g q).ofLp.2 (g t).ofLp.2, hA_snd q, hA_snd t] with
        s hsub hAq hAt
      have hEs : (E.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s =
          ((g q).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s -
          ((g t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s := by
        change (((g q).ofLp.2 - (g t).ofLp.2 : L2Vec (1 * 2)) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s = _
        rw [hsub, Pi.sub_apply]
      rw [hEs, hAq, hAt, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
        Equiv.symm_apply_apply, ↓reduceIte, sub_self, one_ne_zero]
      have h_eq : ((1 / 2 : ℝ) * err1bDpsi (s + q / 2) - (1 / 2 : ℝ) * err1bDpsi (s + t / 2)) ^ 2 =
          ((1 / 2 : ℝ) * |err1bDpsi (s + q / 2) - err1bDpsi (s + t / 2)|) ^ 2 := by
        rw [← mul_sub, mul_pow, mul_pow, sq_abs]
      rw [zero_pow (by norm_num), zero_add, h_eq]
      have hlip := err1bDpsi_lipschitz (s + q / 2) (s + t / 2)
      have hdiff : (s + q / 2) - (s + t / 2) = (q - t) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlip
      have hle : (1 / 2 : ℝ) * |err1bDpsi (s + q / 2) - err1bDpsi (s + t / 2)| ≤
          (1 / 2 : ℝ) * |q - t| := by linarith
      exact (sq_le_sq₀ (mul_nonneg (by norm_num) (abs_nonneg _))
        (mul_nonneg (by norm_num) (abs_nonneg _))).mpr hle
    have hE_norm_sq : ‖E‖ ^ 2 ≤ ((1 / 2 : ℝ) * |q - t|) ^ 2 := by
      rw [norm_rl2_sq, hE_fst, norm_zero, zero_pow (by norm_num), zero_add]
      have hL2_eq : ‖E.ofLp.2‖ ^ 2 =
          ∫ s, ‖((E.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ∂unitMeasure := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq]
      have hm2 := Lp.memLp E.ofLp.2
      have hint : Integrable (fun s => ‖((E.ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2) unitMeasure :=
        (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
      rw [hL2_eq]
      calc (∫ s, ‖((E.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ∂unitMeasure)
          ≤ ∫ _s : ℝ, ((1 / 2 : ℝ) * |q - t|) ^ 2 ∂unitMeasure :=
            integral_mono_ae hint (integrable_const _) hE_snd_ae
        _ = ((1 / 2 : ℝ) * |q - t|) ^ 2 := by
            rw [integral_const, smul_eq_mul, unitMeasure_univ_real, one_mul]
    have hE_le : ‖E‖ ≤ (1 / 2 : ℝ) * |q - t| :=
      (sq_le_sq₀ (norm_nonneg E) (mul_nonneg (by norm_num) (abs_nonneg _))).mp hE_norm_sq
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hq
    change ‖E‖ < ε
    linarith [abs_nonneg (q - t)]
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun q => pieT 2 1 (err1bPieState q)) (g t) (Set.Ici 0) t := by
    intro t ht
    have hbound : ∀ q : ℝ, 0 ≤ q →
        ‖pieT 2 1 (err1bPieState q) - pieT 2 1 (err1bPieState t) - (q - t) • g t‖ ≤
        (1 / 4 : ℝ) * ‖q - t‖ ^ 2 := by
      intro q hq
      let D : RL2 1 (1 * 2) := pieT 2 1 (err1bPieState q) - pieT 2 1 (err1bPieState t) -
        (q - t) • g t
      have hD_fst : D.ofLp.1 = 0 := by
        have hTq : (pieT 2 1 (err1bPieState q)).ofLp.1 = 0 := by
          ext i; fin_cases i
          rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def, err1bPieState_fst]
          simp [PiLp.zero_apply]
        have hTt : (pieT 2 1 (err1bPieState t)).ofLp.1 = 0 := by
          ext i; fin_cases i
          rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def, err1bPieState_fst]
          simp [PiLp.zero_apply]
        change (pieT 2 1 (err1bPieState q)).ofLp.1 - (pieT 2 1 (err1bPieState t)).ofLp.1 -
          (q - t) • (g t).ofLp.1 = 0
        rw [hTq, hTt, hA_fst t, sub_zero, smul_zero, sub_zero]
      have hD_snd_ae : ∀ᵐ s ∂unitMeasure,
          ‖((D.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ≤
            ((1 / 4 : ℝ) * (q - t) ^ 2) ^ 2 := by
        have hsub1 := Lp.coeFn_sub (pieT 2 1 (err1bPieState q)).ofLp.2
          (pieT 2 1 (err1bPieState t)).ofLp.2
        have hsub2 := Lp.coeFn_sub
          ((pieT 2 1 (err1bPieState q)).ofLp.2 - (pieT 2 1 (err1bPieState t)).ofLp.2)
          ((q - t) • (g t).ofLp.2)
        have hsm := Lp.coeFn_smul (q - t) (g t).ofLp.2
        filter_upwards [hsub1, hsub2, hsm, err1b_pieT_snd_ae q hq,
          err1b_pieT_snd_ae t ht, hA_snd t] with s hs1 hs2 hs3 hTq hTt hAs
        have hDs : (D.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s =
            ((pieT 2 1 (err1bPieState q)).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s -
            ((pieT 2 1 (err1bPieState t)).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s -
            (q - t) • ((g t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s := by
          change (((pieT 2 1 (err1bPieState q)).ofLp.2 - (pieT 2 1 (err1bPieState t)).ofLp.2 -
            (q - t) • (g t).ofLp.2 : L2Vec (1 * 2)) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s = _
          rw [hs2, Pi.sub_apply, hs1, Pi.sub_apply, hs3, Pi.smul_apply]
        rw [hDs, hTq, hTt, hAs, EuclideanSpace.norm_sq_eq]
        have hsum_split : (∑ idx : Fin (1 * 2), ‖(WithLp.toLp 2 (fun idx : Fin (1 * 2) =>
              if (finProdFinEquiv.symm idx).2 = 0 then 0 else err1bPsi (s + q / 2)) -
            WithLp.toLp 2 (fun idx : Fin (1 * 2) =>
              if (finProdFinEquiv.symm idx).2 = 0 then 0 else err1bPsi (s + t / 2)) -
            (q - t) • WithLp.toLp 2 (fun idx : Fin (1 * 2) =>
              if (finProdFinEquiv.symm idx).2 = 0 then 0
              else (1 / 2 : ℝ) * err1bDpsi (s + t / 2))).ofLp idx‖ ^ 2) =
            (err1bPsi (s + q / 2) - err1bPsi (s + t / 2) -
              err1bDpsi (s + t / 2) * ((s + q / 2) - (s + t / 2))) ^ 2 := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one,
            Fin.sum_univ_two]
          simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Real.norm_eq_abs, sq_abs, Equiv.symm_apply_apply,
            ↓reduceIte, sub_self, mul_zero, one_ne_zero]
          ring
        rw [hsum_split]
        have hq_b := err1bPsi_quad_bound (s + t / 2) (s + q / 2)
        have hdiff_eq : (s + q / 2) - (s + t / 2) = (q - t) / 2 := by ring
        rw [hdiff_eq] at hq_b ⊢
        have hrhs_eq : ((q - t) / 2) ^ 2 = (1 / 4 : ℝ) * (q - t) ^ 2 := by ring
        rw [hrhs_eq] at hq_b
        have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).mpr hq_b
        rwa [sq_abs] at hsq
      have hD_norm_sq : ‖D‖ ^ 2 ≤ ((1 / 4 : ℝ) * (q - t) ^ 2) ^ 2 := by
        rw [norm_rl2_sq, hD_fst, norm_zero, zero_pow (by norm_num), zero_add]
        have hL2_eq : ‖D.ofLp.2‖ ^ 2 =
            ∫ s, ‖((D.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ∂unitMeasure := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          rw [real_inner_self_eq_norm_sq]
        have hm2 := Lp.memLp D.ofLp.2
        have hint : Integrable (fun s => ‖((D.ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2) unitMeasure :=
          (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
        rw [hL2_eq]
        calc (∫ s, ‖((D.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 2))) s)‖ ^ 2 ∂unitMeasure)
            ≤ ∫ _s : ℝ, ((1 / 4 : ℝ) * (q - t) ^ 2) ^ 2 ∂unitMeasure :=
              integral_mono_ae hint (integrable_const _) hD_snd_ae
          _ = ((1 / 4 : ℝ) * (q - t) ^ 2) ^ 2 := by
              rw [integral_const, smul_eq_mul, unitMeasure_univ_real, one_mul]
      have hD_sq_le : ‖D‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖q - t‖ ^ 2) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using hD_norm_sq
      exact (sq_le_sq₀ (norm_nonneg D) (mul_nonneg (by norm_num) (sq_nonneg _))).mp hD_sq_le
    rw [hasDerivWithinAt_iff_tendsto]
    have htend : Tendsto (fun q : ℝ => (1 / 4 : ℝ) * ‖q - t‖)
        (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
      have hcont : Continuous (fun q : ℝ => (1 / 4 : ℝ) * ‖q - t‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa [sub_self] using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ =>
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with q hq
    by_cases hqt : q = t
    · subst hqt; simp
    · have hnorm_pos : 0 < ‖q - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqt)
      calc ‖q - t‖⁻¹ * ‖pieT 2 1 (err1bPieState q) - pieT 2 1 (err1bPieState t) -
            (q - t) • g t‖
          ≤ ‖q - t‖⁻¹ * ((1 / 4 : ℝ) * ‖q - t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbound q hq) (inv_nonneg.mpr (norm_nonneg _))
        _ = (1 / 4 : ℝ) * ‖q - t‖ := by field_simp [hnorm_pos.ne']
  refine ⟨fun T_end _ => ?_, fun a b ha hab => ?_, fun t _ => ?_⟩
  · have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T_end)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    refine MemLp.of_bound hg_cont.aestronglyMeasurable M₀ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hM₀ s hs
  · have hcont_T : ContinuousOn (fun q => pieT 2 1 (err1bPieState q)) (Set.Icc a b) := by
      intro r hr
      exact (hderiv r (le_trans ha hr.1)).continuousWithinAt.mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))
    have hderiv_right : ∀ r ∈ Set.Ioo a b,
        HasDerivWithinAt (fun q => pieT 2 1 (err1bPieState q)) (g r) (Set.Ioi r) r := by
      intro r hr
      have hr0 : 0 ≤ r := le_trans ha hr.1.le
      exact (hderiv r hr0).mono (Set.Ioi_subset_Ici hr0)
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      hab hcont_T hderiv_right (hg_cont.intervalIntegrable a b)
  · ext i; fin_cases i
    rw [pieC_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
      FourPIParams.toCLM_apply_fst, pieCParams_def]
    simp only [y, C, Cᵢ, err1bPieState, mkRL2_fst, mkRL2_snd, PiLp.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Polynomial.eval_C]
    symm
    refine Finset.sum_eq_zero fun idx _ => ?_
    generalize (finProdFinEquiv.symm idx).2 = k
    fin_cases k <;> simp

public section

/-- Counterexample to the multi-delay converse statement of Lemma 3:
for $K = 2$, $\tau = (1, 2)$, $A = B = C = C_1 = C_2 = 0$, $A_1 = [1]$, $A_2 = [0]$, the
$C^1$ transport trajectory `err1bPieState` with channel 1 identically $0$ and channel 2 equal
to $\phi_2(0, s) = s^2$ satisfies `IsPIESol`, yet:
1. the paper's literal formula $x_0^{\mathrm{lit}}(r) = \phi_2(0, r/2)$ fails `IsDDESol`; and
2. no DDE solution `(x₀, dx₀, x, dx)` exists matching `err1bPieState` in both trajectory and
   initial delay channels (since $x_0$ cannot equal both $0$ and $(r/2)^2$ on $[-1, 0]$). -/
theorem lem3_converse_multidelay_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Aᵢ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![1], !![0]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cᵢ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 0]
    let τ : Fin 2 → ℝ := ![1, 2]
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let x₀_lit : ℝ → EuclideanSpace ℝ (Fin 1) := fun r => pieChannelFun (err1bPieState 0) 1 (r / 2)
    IsPIESol (pieT 2 1) (pieA A Aᵢ τ) (pieB 2 B) (pieC C Cᵢ) err1bPieState u y ∧
      (¬ ∃ (dx₀ dx : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsDDESol A Aᵢ B C Cᵢ τ 2 x₀_lit dx₀ (fun t => (err1bPieState t).ofLp.1) dx u y) ∧
      (¬ ∃ (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsDDESol A Aᵢ B C Cᵢ τ 2 x₀ dx₀ x dx u y ∧
          (∀ t : ℝ, 0 ≤ t → x t = (err1bPieState t).ofLp.1) ∧
          (∀ i : Fin 2, ∀ᵐ s ∂unitMeasure,
            pieChannelFun (err1bPieState 0) i s = x₀ (s * τ i))) := by
  intro A Aᵢ B C Cᵢ τ u y x₀_lit
  refine ⟨err1b_pie_sol, ?_, ?_⟩
  · rintro ⟨dx₀, dx, hDDE⟩
    have hftc := hDDE.2.2.2.1 0 1 (by norm_num) (by norm_num)
    have hzero_rhs : (err1bPieState 1).ofLp.1 - (err1bPieState 0).ofLp.1 = 0 := by
      rw [err1bPieState_fst, err1bPieState_fst, sub_zero]
    rw [hzero_rhs] at hftc
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hdx_int : IntervalIntegrable dx volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hm : Integrable dx (volume.restrict (Set.Icc (-2 : ℝ) 1)) :=
        (hDDE.2.2.1 1 (by norm_num)).integrable one_le_two
      exact IntegrableOn.mono_set hm
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num)))
    have hcomm := proj0.intervalIntegral_comp_comm hdx_int
    have hint0 : (∫ t in (0 : ℝ)..1, proj0 (dx t)) = 0 := by
      rw [hcomm, hftc, map_zero]
    have hval : ∀ t ∈ Set.Ioc (0 : ℝ) 1, proj0 (dx t) = ((t - 1) / 2) ^ 2 := by
      intro t ht
      have hode := hDDE.2.2.2.2.1 t ht.1.le
      have hmem : t - τ 0 ∈ Set.Icc (-2 : ℝ) 0 := by
        have hτ0 : τ 0 = 1 := rfl
        rw [hτ0]
        constructor <;> linarith [ht.1, ht.2]
      have hx_del := (hDDE.2.1 (t - τ 0) hmem).1
      have hτ0 : τ 0 = 1 := rfl
      dsimp only at hx_del
      rw [hτ0] at hx_del
      have hlit_val : x₀_lit (t - 1) = WithLp.toLp 2 ![((t - 1) / 2) ^ 2] := by
        dsimp only [x₀_lit]
        refine err1b_pieChannelFun_1 ((t - 1) / 2) ?_
        constructor <;> linarith [ht.1, ht.2]
      change (dx t).ofLp 0 = ((t - 1) / 2) ^ 2
      rw [hode]
      simp only [A, Aᵢ, B, τ, map_zero, LinearMap.zero_apply, add_zero, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, zero_add]
      rw [hx_del, hlit_val]
      change (∑ j : Fin 1, (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 j *
          (WithLp.toLp 2 ![((t - 1) / 2) ^ 2] : EuclideanSpace ℝ (Fin 1)).ofLp j) +
        (∑ j : Fin 1, (!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 j *
          ((err1bPieState (t - 2)).ofLp.1).ofLp j) = _
      simp
    have hcongr : (∫ t in (0 : ℝ)..1, proj0 (dx t)) = ∫ t in (0 : ℝ)..1, ((t - 1) / 2) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hval t ht
    have heval : (∫ t in (0 : ℝ)..1, ((t - 1) / 2) ^ 2) = (1 / 12 : ℝ) := by
      have hsub := intervalIntegral.integral_comp_sub_right (fun r : ℝ => (r / 2) ^ 2) 1
        (a := (0 : ℝ)) (b := 1)
      simp only [sub_self, zero_sub] at hsub
      rw [hsub]
      have hfn : (fun r : ℝ => (r / 2) ^ 2) = fun r : ℝ => (1 / 4 : ℝ) * r ^ 2 := by
        ext r; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hcongr, heval] at hint0
    norm_num at hint0
  · rintro ⟨x₀, dx₀, x, dx, hDDE, _, hchan⟩
    have hdx₀_int : IntegrableOn dx₀ (Set.uIcc (-2 : ℝ) 0) volume := by
      rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)]
      exact hDDE.1.1.integrable one_le_two
    have hprim : ContinuousOn (fun r => ∫ s in (-2 : ℝ)..r, dx₀ s) (Set.Icc (-2 : ℝ) 0) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval hdx₀_int
      rwa [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at h1
    have hx₀_cont : ContinuousOn x₀ (Set.Icc (-2 : ℝ) 0) := by
      have heq : Set.EqOn x₀ (fun r => x₀ (-2) + ∫ s in (-2 : ℝ)..r, dx₀ s)
          (Set.Icc (-2 : ℝ) 0) := by
        intro r hr
        dsimp only
        rw [hDDE.1.2 (-2) r le_rfl hr.1 hr.2]
        abel
      exact (continuousOn_const.add hprim).congr heq
    let f : ℝ → ℝ := fun r => (x₀ r).ofLp 0
    have hf_cont : ContinuousOn f (Set.Icc (-2 : ℝ) 0) := by
      have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
      exact hcoord.comp_continuousOn hx₀_cont
    have hf_zero : ∀ᵐ r ∂volume.restrict (Set.Ioc (-1 : ℝ) 0), f r = 0 := by
      have h0 := hchan 0
      have h0_vol := (ae_restrict_iff' measurableSet_Icc).mp h0
      filter_upwards [ae_restrict_of_ae h0_vol, ae_restrict_mem measurableSet_Ioc] with r hr hrIoc
      have hrIcc : r ∈ Set.Icc (-1 : ℝ) 0 := Set.Ioc_subset_Icc_self hrIoc
      have hch := hr hrIcc
      rw [err1b_pieChannelFun_0 r hrIcc] at hch
      have hτ0 : τ 0 = 1 := rfl
      rw [hτ0, mul_one] at hch
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hch
      simpa [f] using this.symm
    have hLHS : (∫ r in (-1 : ℝ)..0, |f r - (r / 2) ^ 2|) = (1 / 12 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      have hae : (fun r => |f r - (r / 2) ^ 2|) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 0)]
          fun r => (r / 2) ^ 2 := by
        filter_upwards [hf_zero] with r hr
        rw [hr, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      have hfn : (fun r : ℝ => (r / 2) ^ 2) = fun r : ℝ => (1 / 4 : ℝ) * r ^ 2 := by
        ext r; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hf_sq : ∀ᵐ s ∂volume.restrict (Set.Ioc (-1 / 2 : ℝ) 0), f (2 * s) = s ^ 2 := by
      have h1 := hchan 1
      have h1_vol := (ae_restrict_iff' measurableSet_Icc).mp h1
      filter_upwards [ae_restrict_of_ae h1_vol, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hsIoc.1], hsIoc.2⟩
      have hch := hs hsIcc
      rw [err1b_pieChannelFun_1 s hsIcc] at hch
      have hτ1 : τ 1 = 2 := rfl
      rw [hτ1, mul_comm s 2] at hch
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hch
      simpa [f] using this.symm
    have hRHS : (∫ s in (-1 / 2 : ℝ)..0, |f (2 * s) - (2 * s / 2) ^ 2|) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
      have hae : (fun s => |f (2 * s) - (2 * s / 2) ^ 2|) =ᵐ[
            volume.restrict (Set.Ioc (-1 / 2 : ℝ) 0)]
          fun _ => (0 : ℝ) := by
        filter_upwards [hf_sq] with s hs
        rw [hs, show (2 * s / 2 : ℝ) = s by ring, sub_self, abs_zero]
      rw [integral_congr_ae hae, integral_zero]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun r : ℝ => |f r - (r / 2) ^ 2|) (by norm_num : (2 : ℝ) ≠ 0)
      (a := (-1 / 2 : ℝ)) (b := 0)
    rw [smul_eq_mul, show (2 : ℝ) * (-1 / 2) = -1 by norm_num, mul_zero, hRHS, hLHS] at hcomp
    norm_num at hcomp

/-! ### Erratum 2: Lemma 8 Failure Without Invertibility of $\mathcal{T}$ -/

/-- Counterexample to literal Lemma 8 (`\label{stage1}`, Section 4.3) without an invertibility
or regularity assumption on $\mathcal{T} \in \Pi_{n,n}^{m,m}$: on $\mathbb{R}L_2^{2, 0}$
($m = 2, n = 0$), taking $\mathcal{T} = \mathrm{diag}(1, 0)$,
$\mathcal{A} = \begin{pmatrix}-1 & 1 \\ 0 & 0\end{pmatrix}$, $\mathcal{B} = 0$,
$\mathcal{P} = I$, $\mathcal{Z} = 0$, $\delta = 1$, and $\alpha = 1/2$, all 4-PI and dual LPI
hypotheses of Equation (9) hold ($\mathcal{A}\mathcal{P}\mathcal{T}^* +
\mathcal{T}\mathcal{P}\mathcal{A}^* + \mathcal{T}\mathcal{P}\mathcal{T}^* =
\mathrm{diag}(-1, 0) \preccurlyeq 0$), yet for every feedback operator $\mathcal{K}$ the
primal trajectory $\mathbf{x}(t) = (1 - e^{-t}, 1)$ solves
$\partial_t (\mathcal{T}\mathbf{x}) = (\mathcal{A} + \mathcal{B}\mathcal{K})\mathbf{x}$
with $\mathcal{T}\mathbf{x}(0) = 0$ and $\mathcal{T}\mathbf{x}(1) = (1 - e^{-1}, 0) \neq 0$,
refuting `IsPIEExpStable`. -/
theorem lem8_singular_T_counterexample :
    let T_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let A_mat : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, 0]
    let T : RL2 2 0 →L[ℝ] RL2 2 0 :=
      (⟨T_mat, 0, 0, 0, 0, 0⟩ : FourPIParams 2 0 2 0).toCLM
    let A : RL2 2 0 →L[ℝ] RL2 2 0 :=
      (⟨A_mat, 0, 0, 0, 0, 0⟩ : FourPIParams 2 0 2 0).toCLM
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0 := 0
    let C : RL2 2 0 →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
    let P : RL2 2 0 →L[ℝ] RL2 2 0 := ContinuousLinearMap.id ℝ (RL2 2 0)
    let Z : RL2 2 0 →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
    IsFourPI T ∧ IsFourPI A ∧
      IsFourPI (B.comp (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap) ∧
      IsFourPI P ∧
      IsFourPI ((rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp Z) ∧
      P.adjoint = P ∧ OpCoercive P 1 ∧
      OpNonpos (A.comp (P.comp T.adjoint) + T.comp (P.comp A.adjoint) +
        B.comp (Z.comp T.adjoint) + T.comp (Z.adjoint.comp B.adjoint) +
        (2 * (1 / 2 : ℝ)) • (T.comp (P.comp T.adjoint))) ∧
      ∀ K : RL2 2 0 →L[ℝ] EuclideanSpace ℝ (Fin 1),
        ¬ IsPIEExpStable T (A + B.comp K)
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0) C (1 / 2 : ℝ) := by
  intro T_mat A_mat T A B C P Z
  have hT_pi : IsFourPI T := ⟨⟨T_mat, 0, 0, 0, 0, 0⟩, rfl⟩
  have hA_pi : IsFourPI A := ⟨⟨A_mat, 0, 0, 0, 0, 0⟩, rfl⟩
  have hB_pi :
      IsFourPI (B.comp (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap) := by
    simpa [B] using isFourPI_zero 2 0 1 0
  have hP_pi : IsFourPI P := isFourPI_id 2 0
  have hZ_pi : IsFourPI ((rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp Z) := by
    simpa [Z] using isFourPI_zero 1 0 2 0
  have hP_sa : P.adjoint = P := ContinuousLinearMap.adjoint_id
  have hP_coerc : OpCoercive P 1 := by
    intro v
    rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hT_fst : ∀ (v : RL2 2 0),
      (T v).ofLp.1 = WithLp.toLp 2 ![v.ofLp.1.ofLp 0, 0] := by
    intro v
    ext i; fin_cases i
    · dsimp only [T]
      rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp]
      dsimp only
      simp [T_mat, Fin.sum_univ_two]
    · dsimp only [T]
      rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp]
      dsimp only
      simp [T_mat, Fin.sum_univ_two]
  have hT_sa : T.adjoint = T := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [inner_rl2_eq, inner_rl2_eq]
    have hbot0 : ∀ w₁ w₂ : L2Vec 0, ⟪w₁, w₂⟫_ℝ = 0 := by
      intro w₁ w₂
      rw [MeasureTheory.L2.inner_def]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
      simp [PiLp.inner_apply]
    rw [hbot0, hbot0, add_zero, add_zero, hT_fst u, hT_fst v,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [RCLike.inner_apply]
  have hLPI : OpNonpos (A.comp (P.comp T.adjoint) + T.comp (P.comp A.adjoint) +
      B.comp (Z.comp T.adjoint) + T.comp (Z.adjoint.comp B.adjoint) +
      (2 * (1 / 2 : ℝ)) • (T.comp (P.comp T.adjoint))) := by
    intro v
    have hZ_adj : Z.adjoint = 0 := by simp [Z]
    have hsimp : (A.comp (P.comp T.adjoint) + T.comp (P.comp A.adjoint) +
        B.comp (Z.comp T.adjoint) + T.comp (Z.adjoint.comp B.adjoint) +
        (2 * (1 / 2 : ℝ)) • (T.comp (P.comp T.adjoint))) v =
        A (T v) + T (A.adjoint v) + T (T v) := by
      simp [P, B, Z, hT_sa, hZ_adj]
    rw [hsimp, inner_add_right, inner_add_right]
    have hmid : ⟪v, T (A.adjoint v)⟫_ℝ = ⟪v, A (T v)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left T, hT_sa,
        ContinuousLinearMap.adjoint_inner_right A, real_inner_comm]
    rw [hmid]
    have hbot0 : ∀ w₁ w₂ : L2Vec 0, ⟪w₁, w₂⟫_ℝ = 0 := by
      intro w₁ w₂
      rw [MeasureTheory.L2.inner_def]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
      simp [PiLp.inner_apply]
    have hAT_fst : (A (T v)).ofLp.1 = WithLp.toLp 2 ![-v.ofLp.1.ofLp 0, 0] := by
      ext i; fin_cases i
      · dsimp only [A]
        rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp, hT_fst v]
        dsimp only
        simp [A_mat, Fin.sum_univ_two]
      · dsimp only [A]
        rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp, hT_fst v]
        dsimp only
        simp [A_mat, Fin.sum_univ_two]
    have h1 : ⟪v, A (T v)⟫_ℝ = -(v.ofLp.1.ofLp 0) ^ 2 := by
      rw [inner_rl2_eq, hbot0, add_zero, hAT_fst, PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply]
      ring
    have h2 : ⟪v, T (T v)⟫_ℝ = (v.ofLp.1.ofLp 0) ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left T, hT_sa, real_inner_self_eq_norm_sq,
        norm_rl2_sq]
      have hsnd0 : ‖(T v).ofLp.2‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hbot0]
      rw [hsnd0, add_zero, hT_fst v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
    nlinarith [sq_nonneg (v.ofLp.1.ofLp 0)]
  refine ⟨hT_pi, hA_pi, hB_pi, hP_pi, hZ_pi, hP_sa, hP_coerc, hLPI, fun K hstab => ?_⟩
  rcases hstab with ⟨_, M, _, hbound⟩
  let e0 : RL2 2 0 := mkRL2 (WithLp.toLp 2 ![1, 0]) 0
  let x : ℝ → RL2 2 0 := fun t => mkRL2 (WithLp.toLp 2 ![1 - Real.exp (-t), 1]) 0
  have he0_snd : e0.ofLp.2 = 0 := rfl
  have hx_snd : ∀ t : ℝ, (x t).ofLp.2 = 0 := fun _ => rfl
  have hAx : ∀ t : ℝ, (A + B.comp K) (x t) = Real.exp (-t) • e0 := by
    intro t
    have hB0 : B = 0 := rfl
    rw [hB0, ContinuousLinearMap.zero_comp, add_zero]
    refine rl2_ext ?_ ?_
    · ext i; fin_cases i
      · dsimp only [A]
        rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp]
        dsimp only [x, e0]
        rw [WithLp.ofLp_smul, Prod.smul_fst, mkRL2_fst, mkRL2_fst]
        simp [A_mat, Fin.sum_univ_two]
      · dsimp only [A]
        rw [FourPIParams.toCLM_apply_fst, WithLp.ofLp_toLp]
        dsimp only [x, e0]
        rw [WithLp.ofLp_smul, Prod.smul_fst, mkRL2_fst, mkRL2_fst]
        simp [A_mat, Fin.sum_univ_two]
    · exact Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _)
  have hTx : ∀ t : ℝ, T (x t) = (1 - Real.exp (-t)) • e0 := by
    intro t
    refine rl2_ext ?_ ?_
    · ext i; fin_cases i
      · rw [hT_fst (x t)]
        simp [x, e0, mkRL2_def]
      · rw [hT_fst (x t)]
        simp [e0, mkRL2_def]
    · exact Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _)
  have hAx_cont : Continuous (fun t : ℝ => (A + B.comp K) (x t) +
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0) 0) := by
    have heq : (fun t : ℝ => (A + B.comp K) (x t) +
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0) 0) = fun t => Real.exp (-t) • e0 := by
      ext1 t
      simp [hAx t]
    rw [heq]
    exact (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hsol : IsPIESol T (A + B.comp K) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0) C
      x (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun T_end _ => ?_, fun a b _ _ => ?_, fun t _ => by simp [C]⟩
    · have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T_end)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAx_cont.continuousOn
      refine MemLp.of_bound hAx_cont.aestronglyMeasurable M₀ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hM₀ s hs
    · have hcongr : ∫ r in a..b, ((A + B.comp K) (x r) +
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 2 0) 0) =
          ∫ r in a..b, Real.exp (-r) • e0 := by
        refine intervalIntegral.integral_congr fun r _ => ?_
        simp [hAx r]
      rw [hcongr, hTx b, hTx a]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => (1 - Real.exp (-r)) • e0) (fun r _ => ?_)
        (((Real.continuous_exp.comp continuous_neg).smul continuous_const).intervalIntegrable a b)
      have hd_scalar : HasDerivAt (fun r : ℝ => 1 - Real.exp (-r)) (Real.exp (-r)) r := by
        have h1 := ((hasDerivAt_neg r).exp).const_sub 1
        simpa using h1
      exact hd_scalar.smul_const e0
  have hdec := hbound x (fun _ => 0) hsol 1 zero_le_one
  have hT0 : T (x 0) = 0 := by simp [hTx 0]
  have hT1_pos : 0 < ‖T (x 1)‖ := by
    rw [hTx 1, norm_smul, Real.norm_eq_abs]
    have h1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have he0_pos : 0 < ‖e0‖ := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd, norm_zero, zero_pow (by norm_num), add_zero,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg e0]
    exact mul_pos (abs_pos.mpr h1.ne') he0_pos
  rw [hT0, norm_zero, mul_zero, zero_mul] at hdec
  linarith

/-! ### Erratum 3: Definition 9 Coercivity Placement Error -/

/-- The literal coercivity condition $\mathcal{R}^* \mathcal{R} \succcurlyeq \epsilon I$
($\epsilon > 0$) on the left operator $\mathcal{R}$ in Definition 9
forces every right annihilator $\mathcal{S}$ ($\mathcal{R}(\mathcal{S}\mathbf{x}) = 0$)
to vanish identically. -/
theorem literal_def9_right_annihilator_trivial {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (R : H₂ →L[ℝ] H₃) (S : H₁ →L[ℝ] H₂)
    (hann : ∀ x : H₁, R (S x) = 0)
    (hcoerc : ∃ ε : ℝ, 0 < ε ∧ OpCoercive (R.adjoint.comp R) ε) :
    S = 0 := by
  obtain ⟨ε, hε, hcoerc⟩ := hcoerc
  ext x
  have h1 := hcoerc (S x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right R, hann x,
    inner_zero_left] at h1
  have hsq : ‖S x‖ ^ 2 ≤ 0 := by nlinarith [hε, sq_nonneg ‖S x‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- The SOF right annihilator pair $(\mathcal{V}, \mathcal{S})$ in Theorem 11 satisfies the
corrected definition (`IsRightAnnihilator` together with
annihilator coercivity $\mathcal{S}^*\mathcal{S} \succcurlyeq I$), yet whenever $m > 0$ it
is nontrivial ($\mathcal{S} \neq 0$) and $\mathcal{V}^*\mathcal{V}$ fails coercivity
(contradicting the literal Definition 9 condition). -/
theorem sof_V_S_fails_literal_def9 {n_u n_y m n : ℕ} (hm : 0 < m)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    let V_rl2 : RL2 (n_u + m) n →L[ℝ] RL2 n_u 0 :=
      (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp
        ((sofBlockV C K_op L).comp (rl2ToAugCLM n_u m n))
    let S_rl2 : RL2 m n →L[ℝ] RL2 (n_u + m) n :=
      (augToRL2CLM n_u m n).comp (sofBlockS C K_op L)
    IsRightAnnihilator V_rl2 S_rl2 ∧
      OpCoercive (S_rl2.adjoint.comp S_rl2) 1 ∧
      S_rl2 ≠ 0 ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ OpCoercive (V_rl2.adjoint.comp V_rl2) ε := by
  intro V_rl2 S_rl2
  have hAnn : IsRightAnnihilator V_rl2 S_rl2 :=
    ⟨isFourPI_sofV_rl2 C hC K_op hK L, isFourPI_sofS_rl2 C hC K_op hK L, fun x => by
      simp only [V_rl2, S_rl2, ContinuousLinearMap.comp_apply, rl2ToAugCLM_augToRL2CLM,
        sofBlockV_comp_sofBlockS]
      exact map_zero _⟩
  have hCoerc : OpCoercive (S_rl2.adjoint.comp S_rl2) 1 := by
    intro x
    rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right S_rl2,
      real_inner_self_eq_norm_sq]
    dsimp only [S_rl2]
    rw [ContinuousLinearMap.comp_apply, augToRL2CLM_norm, sofBlockS_apply]
    have hsq : ‖(WithLp.toLp 2 ((Matrix.toEuclideanLin L).toContinuousLinearMap (C x) - K_op x, x) :
        AugState n_u m n)‖ ^ 2 =
        ‖(Matrix.toEuclideanLin L).toContinuousLinearMap (C x) - K_op x‖ ^ 2 + ‖x‖ ^ 2 := by
      simpa [sq] using WithLp.prod_norm_sq_eq_of_L2
        (WithLp.toLp 2 ((Matrix.toEuclideanLin L).toContinuousLinearMap (C x) - K_op x, x) :
          AugState n_u m n)
    rw [hsq]
    linarith [sq_nonneg ‖(Matrix.toEuclideanLin L).toContinuousLinearMap (C x) - K_op x‖]
  have hS_ne : S_rl2 ≠ 0 := by
    intro h0
    let idx0 : Fin m := ⟨0, hm⟩
    let e0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single idx0 (1 : ℝ))
    let x0 : RL2 m n := mkRL2 e0 0
    have hx0_pos : 0 < ‖x0‖ ^ 2 := by
      rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd, norm_zero, zero_pow (by norm_num), add_zero,
        EuclideanSpace.norm_sq_eq]
      have h1 : (1 : ℝ) ≤ ∑ j : Fin m, ‖e0.ofLp j‖ ^ 2 := by
        have hterm : ‖e0.ofLp idx0‖ ^ 2 = 1 := by simp [e0]
        calc (1 : ℝ) = ‖e0.ofLp idx0‖ ^ 2 := hterm.symm
          _ ≤ ∑ j : Fin m, ‖e0.ofLp j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg ‖e0.ofLp j‖) (Finset.mem_univ idx0)
      linarith
    have hbad := hCoerc x0
    rw [h0, ContinuousLinearMap.comp_zero, zero_apply, inner_zero_right, one_mul] at hbad
    linarith
  exact ⟨hAnn, hCoerc, hS_ne,
    fun h => hS_ne (literal_def9_right_annihilator_trivial V_rl2 S_rl2 hAnn.2.2 h)⟩

/-- The SOF right annihilator pair $(\mathcal{U}, \mathcal{R})$ in Theorem 11 satisfies the
corrected definition (`IsRightAnnihilator` together with
isometric coercivity $\mathcal{R}^*\mathcal{R} = I \succcurlyeq I$), yet whenever $m > 0$ it
is nontrivial ($\mathcal{R} \neq 0$) and $\mathcal{U}^*\mathcal{U}$ fails coercivity. -/
theorem sof_U_R_fails_literal_def9 {n_u m n : ℕ} (hm : 0 < m) :
    let U_rl2 : RL2 (n_u + m) n →L[ℝ] RL2 n_u 0 :=
      (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp
        ((sofBlockU n_u m n).comp (rl2ToAugCLM n_u m n))
    let R_rl2 : RL2 m n →L[ℝ] RL2 (n_u + m) n :=
      (augToRL2CLM n_u m n).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u))
            (RL2 m n)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)))
    IsRightAnnihilator U_rl2 R_rl2 ∧
      OpCoercive (R_rl2.adjoint.comp R_rl2) 1 ∧
      R_rl2 ≠ 0 ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ OpCoercive (U_rl2.adjoint.comp U_rl2) ε := by
  intro U_rl2 R_rl2
  have hAnn : IsRightAnnihilator U_rl2 R_rl2 :=
    ⟨isFourPI_sofU_rl2 n_u m n, isFourPI_sofR_rl2 n_u m n, fun x => by
      simp only [U_rl2, R_rl2, ContinuousLinearMap.comp_apply, rl2ToAugCLM_augToRL2CLM,
        sofBlockU_apply, ContinuousLinearMap.inr_apply]
      change (rl2ZeroEquiv n_u) (0 : EuclideanSpace ℝ (Fin n_u)) = 0
      exact map_zero _⟩
  have hCoerc : OpCoercive (R_rl2.adjoint.comp R_rl2) 1 := by
    intro x
    rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right R_rl2,
      real_inner_self_eq_norm_sq]
    dsimp only [R_rl2]
    rw [ContinuousLinearMap.comp_apply, augToRL2CLM_norm]
    have hsq : ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n_u)), x) : AugState n_u m n)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      have h1 : ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n_u)), x) : AugState n_u m n)‖ ^ 2 =
          ‖(0 : EuclideanSpace ℝ (Fin n_u))‖ ^ 2 + ‖x‖ ^ 2 := by
        simp [sq]
      rw [h1, norm_zero, zero_pow (by norm_num), zero_add]
    change ‖x‖ ^ 2 ≤ ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n_u)), x) :
        AugState n_u m n)‖ ^ 2
    rw [hsq]
  have hR_ne : R_rl2 ≠ 0 := by
    intro h0
    let idx0 : Fin m := ⟨0, hm⟩
    let e0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single idx0 (1 : ℝ))
    let x0 : RL2 m n := mkRL2 e0 0
    have hx0_pos : 0 < ‖x0‖ ^ 2 := by
      rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd, norm_zero, zero_pow (by norm_num), add_zero,
        EuclideanSpace.norm_sq_eq]
      have h1 : (1 : ℝ) ≤ ∑ j : Fin m, ‖e0.ofLp j‖ ^ 2 := by
        have hterm : ‖e0.ofLp idx0‖ ^ 2 = 1 := by simp [e0]
        calc (1 : ℝ) = ‖e0.ofLp idx0‖ ^ 2 := hterm.symm
          _ ≤ ∑ j : Fin m, ‖e0.ofLp j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg ‖e0.ofLp j‖) (Finset.mem_univ idx0)
      linarith
    have hbad := hCoerc x0
    rw [h0, ContinuousLinearMap.comp_zero, zero_apply, inner_zero_right, one_mul] at hbad
    linarith
  exact ⟨hAnn, hCoerc, hR_ne,
    fun h => hR_ne (literal_def9_right_annihilator_trivial U_rl2 R_rl2 hAnn.2.2 h)⟩

end

end Papers.arxiv_2605_16631
