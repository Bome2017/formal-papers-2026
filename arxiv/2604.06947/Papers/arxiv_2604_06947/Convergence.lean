module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Papers.arxiv_2604_06947.Compactness
public import Papers.arxiv_2604_06947.DiscreteToContinuum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Convergence of Monotone Quantised Schemes (Theorem 2.7)

Complete formalization of Theorem 2.7 of Park, Ha, and Kang
(`arXiv:2604.06947`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Subsequence convergence to a global Kružkov entropy solution**
   (`fqnm_convergence_to_kruzkov_entropy_solution`): combining space-time Helly compactness
   (`Compactness.lean`) and the discrete-to-continuum Kružkov entropy passage
   (`DiscreteToContinuum.lean`), every sequence of monotone conservative FQNM reconstructions
   with $\Delta t_m = \lambda \Delta x_m \to 0$, $\delta_m / \Delta x_m \to 0$,
   $N_m \Delta x_m \to \infty$, uniform initial $L^\infty$ and BV bounds, and $L^1_{\mathrm{loc}}$
   initial approximation admits a subsequence converging in $L^1_{\mathrm{loc}}$ (at every time
   slice $t \ge 0$ and a.e. on $(0, \infty) \times \mathbb{R}$) to a global Cauchy-problem 1D
   Kružkov entropy solution `TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u`.
2. **Uniqueness and full-sequence convergence** (`fqnm_convergence_full_sequence`): when
   additionally $f \in C^1(\mathbb{R})$ and $u_0 \in L^\infty(\mathbb{R})$, Kružkov uniqueness
   (`TauCeti.PDE.kruzkov1D_uniqueness_ae`) implies that all entropy solutions coincide a.e. at
   every $t \ge 0$ and the **entire** sequence of reconstructed FQNM solutions converges in
   $L^1_{\mathrm{loc}}(\mathbb{R})$ (at every $t \ge 0$) and in
   $L^1_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ to the unique entropy solution $u$.
3. **Lax–Friedrichs $C^1$ specialization** (`fqnm_laxFriedrichs_convergence_of_contDiff`):
   instantiates the theorem directly for the Lax–Friedrichs flux splitting
   $f^\pm(u) = \frac{1}{2}(f(u) \pm \alpha u)$ with $f \in C^1(\mathbb{R})$ and
   $|f'(u)| \le \alpha$.
4. **Non-vacuity witness** (`fqnm_convergence_nonvacuity_witness`): jointly instantiates every
   hypothesis of `fqnm_laxFriedrichs_convergence_of_contDiff` on a non-constant compactly
   supported step-pulse transport problem ($f(u) = u$, $\alpha = 1$, $\lambda = 1/2$,
   $u_0 = \mathbf{1}_{[0, 1)}$).

## Main declarations

- `Papers.arxiv_2604_06947.fqnm_convergence_to_kruzkov_entropy_solution`
- `Papers.arxiv_2604_06947.fqnm_convergence_full_sequence`
- `Papers.arxiv_2604_06947.fqnm_laxFriedrichs_convergence_of_contDiff`
- `Papers.arxiv_2604_06947.fqnm_convergence_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.2):
  - `\label{thm:convergence}` (Theorem 2.7): all four main theorems in this module.

## Formalization Notes

Builds on the repaired discrete CFL slope condition `HasDiscreteCFLSlope` from
`Papers/arxiv_2604_06947/StabilityAndErrata.lean` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ### 1. Subsequence Convergence to a Global Kružkov Entropy Solution -/

section SubsequenceConvergence

private lemma dt_tendsto_zero {dx dt : ℕ → ℝ} {lam : ℝ}
    (hdt_eq : ∀ m, dt m = lam * dx m) (hdx_lim : Tendsto dx atTop (𝓝 0)) :
    Tendsto dt atTop (𝓝 0) := by
  have h := hdx_lim.const_mul lam
  simp only [mul_zero] at h
  exact h.congr fun m ↦ (hdt_eq m).symm

/-- **Subsequence convergence to a global 1D Kružkov entropy solution (Theorem 2.7)**:
Let $f = f^+ + f^-$ be a monotone flux splitting with $\alpha$-Lipschitz parts, and consider a
sequence of monotone conservative FQNM schemes with $\Delta t_m = \lambda \Delta x_m \to 0$,
$\delta_m / \Delta x_m \to 0$, $N_m \Delta x_m \to \infty$, repaired discrete CFL condition
`HasDiscreteCFLSlope`, uniform initial $L^\infty$ bound $M$, uniform initial BV bound $V$, and
initial $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence to $u_0$. Then there exist a strictly
increasing subsequence $\varphi$ and a global Cauchy-problem 1D Kružkov entropy solution
`TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u` such that the reconstructed FQNM fields along
$\varphi$ converge to $u$ in $L^1([-R, R])$ at every $t \ge 0$ and a.e. on
$(0, \infty) \times \mathbb{R}$. -/
theorem fqnm_convergence_to_kruzkov_entropy_solution
    {f fPos fNeg : ℝ → ℝ} (hsplit : IsMonotoneFluxSplitting f fPos fNeg)
    {α : ℝ} (hα : 0 ≤ α)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    {dx dt δ : ℕ → ℝ} (hdx : ∀ m, 0 < dx m) (hdt : ∀ m, 0 < dt m) (hδ : ∀ m, 0 < δ m)
    {lam : ℝ} (hlam : 0 < lam) (hdt_eq : ∀ m, dt m = lam * dx m)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hδ_dx_lim : Tendsto (fun m ↦ δ m / dx m) atTop (𝓝 0))
    (hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop)
    (hcfl : ∀ m, HasDiscreteCFLSlope (transferPos fPos (dt m) (dx m) (δ m))
      (transferNeg fNeg (dt m) (dx m) (δ m)))
    (q₀ : ∀ m, ZMod (N m) → ℤ)
    {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ M)
    (hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ V)
    {u₀ : ℝ → ℝ} (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField (dt m) (dx m) (δ m)
          (countFlux (transferPos fPos (dt m) (dx m) (δ m))
            (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m) 0 x - u₀ x|)
        atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u ∧
      (∀ t x : ℝ, |u t x| ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
        Tendsto (fun k ↦ ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt (φ k)) (dx (φ k)) (δ (φ k))
            (countFlux (transferPos fPos (dt (φ k)) (dx (φ k)) (δ (φ k)))
              (transferNeg fNeg (dt (φ k)) (dx (φ k)) (δ (φ k))))
            (q₀ (φ k)) t x - u t x|)
          atTop (𝓝 0)) ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
        Tendsto (fun k ↦
          fqnmSpaceTimeField (dt (φ k)) (dx (φ k)) (δ (φ k))
            (countFlux (transferPos fPos (dt (φ k)) (dx (φ k)) (δ (φ k)))
              (transferNeg fNeg (dt (φ k)) (dx (φ k)) (δ (φ k))))
            (q₀ (φ k)) p.1 p.2)
          atTop (𝓝 (u p.1 p.2))) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ R : ℝ, 0 < R →
        ∫ x in Set.Icc (-R) R, |u t₂ x - u t₁ x| ≤ (2 * V / lam) * |t₂ - t₁|) := by
  have hdt_lim : Tendsto dt atTop (𝓝 0) := dt_tendsto_zero hdt_eq hdx_lim
  have hPos : ∀ m, Monotone (transferPos fPos (dt m) (dx m) (δ m)) := fun m ↦
    monotone_transferPos hsplit.2.1 (div_nonneg (hdt m).le (hdx m).le) (hδ m)
  have hNeg : ∀ m, Antitone (transferNeg fNeg (dt m) (dx m) (δ m)) := fun m ↦
    antitone_transferNeg hsplit.2.2 (div_nonneg (hdt m).le (hdx m).le) (hδ m)
  obtain ⟨φ, u, hφ_mono, hu_meas, hu_bd, hae, hslice, htime_lip, hinit⟩ :=
    fqnmSpaceTimeField_exists_subseq_tendsto_l1_loc hPos hNeg hcfl hdx hdt hδ hlam hdt_eq
      hdx_lim hdt_lim hper_lim q₀ hM0 hV0 hM_init hV_init hu₀_loc hu₀_lim
  have hu_memLp : MemLp (Function.uncurry u) ⊤
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hu_bd p.1 p.2)
  have hu_loc : ∀ t ≥ 0, LocallyIntegrable (u t) volume := fun t _ ↦ by
    refine locallyIntegrable_iff.mpr fun K hK ↦
      IntegrableOn.of_bound hK.measure_lt_top
        (hu_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd t x)
  have hu_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
    intro K hK t₀ ht₀
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max R0 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
    have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
      have hx' := hR0 hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
      exact abs_le.mp (hx'.trans (le_max_left R0 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t ↦ ENNReal.ofReal ((2 * V / lam) * |t - t₀|))
          (𝓝[Set.Ici 0] t₀) (𝓝 0) from ?_)
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    · have h0 : Tendsto (fun t : ℝ ↦ (2 * V / lam) * |t - t₀|) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t - t₀|) :=
          continuous_abs.comp (continuous_id.sub continuous_const)
        have hc : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝 t₀) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := t₀)).tendsto
        simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (2 * V / lam)
      have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      rw [ENNReal.ofReal_zero] at h1
      exact h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 ≤ t := ht
      have hmono_mu : volume.restrict K ≤ volume.restrict (Set.Icc (-R) R) :=
        Measure.restrict_mono hK_sub le_rfl
      have hle1 : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) ≤
          eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict (Set.Icc (-R) R)) :=
        eLpNorm_mono_measure _ hmono_mu
      have hmeas_diff : Measurable (fun x : ℝ ↦ u t x - u t₀ x) :=
        (hu_meas.comp (measurable_const.prodMk measurable_id)).sub
          (hu_meas.comp (measurable_const.prodMk measurable_id))
      have hint_diff : IntegrableOn (fun x ↦ |u t x - u t₀ x|) (Set.Icc (-R) R) volume := by
        refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (continuous_abs.measurable.comp hmeas_diff).aestronglyMeasurable
          (2 * M) (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (u t x) (u t₀ x), hu_bd t x, hu_bd t₀ x])
      have heq : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict (Set.Icc (-R) R)) =
          ENNReal.ofReal (∫ x in Set.Icc (-R) R, |u t x - u t₀ x|) := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · simp_rw [Real.eNorm_eq_ofReal_abs]
          exact (ofReal_integral_eq_lintegral_ofReal hint_diff
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
        · exact hmeas_diff.aestronglyMeasurable
      rw [heq] at hle1
      exact hle1.trans (ENNReal.ofReal_le_ofReal (htime_lip t₀ t ht₀ ht0 R hR))
  have hNeφ : ∀ k, NeZero ((N ∘ φ) k) := fun k ↦ inferInstanceAs (NeZero (N (φ k)))
  have hent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
      (Function.uncurry u) :=
    satisfiesKruzkovEntropy1DOn_of_fqnm_ae_limit hsplit hα hlipPos hlipNeg
      (N := N ∘ φ) (dx := dx ∘ φ) (dt := dt ∘ φ) (δ := δ ∘ φ)
      (fun k ↦ hdx (φ k)) (fun k ↦ hdt (φ k)) (fun k ↦ hδ (φ k))
      hlam (fun k ↦ hdt_eq (φ k))
      (hdx_lim.comp hφ_mono.tendsto_atTop)
      (hδ_dx_lim.comp hφ_mono.tendsto_atTop)
      (hper_lim.comp hφ_mono.tendsto_atTop)
      (fun k ↦ hcfl (φ k)) (fun k ↦ q₀ (φ k))
      hM0 hV0 (fun k ↦ hM_init (φ k)) (fun k ↦ hV_init (φ k))
      hu_meas hu_bd hae
  have hsol : TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u :=
    TauCeti.PDE.isKruzkovEntropySolution1D_iff.mpr ⟨hu_memLp, hu_loc, hinit, hu_cont, hent⟩
  exact ⟨φ, u, hφ_mono, hsol, hu_bd, hslice, hae, htime_lip⟩

end SubsequenceConvergence

/-! ### 2. Uniqueness and Full-Sequence Convergence -/

section FullSequenceConvergence

private lemma exists_strictMono_not_lt {a : ℕ → ℝ} {ε : ℝ}
    (h : ¬ ∀ᶠ m in atTop, a m < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ε ≤ a (ψ k) := by
  have hfreq : ∀ n : ℕ, ∃ m ≥ n, ε ≤ a m := by
    intro n
    by_contra hall
    push Not at hall
    exact h (eventually_atTop.mpr ⟨n, hall⟩)
  let seq : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by
    change seq k < (hfreq (seq k + 1)).choose
    exact Nat.lt_of_succ_le (hfreq (seq k + 1)).choose_spec.1
  refine ⟨seq, hmono, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hfreq 0).choose_spec.2
  | succ k => exact (hfreq (seq k + 1)).choose_spec.2

private lemma locallyIntegrable_of_memLp_top {g : ℝ → ℝ} (hg : MemLp g ⊤ volume) :
    LocallyIntegrable g volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  exact (hg.mono_measure Measure.restrict_le_self).integrable le_top

/-- **Full-sequence convergence to the unique 1D Kružkov entropy solution (Theorem 2.7)**:
Under the hypotheses of `fqnm_convergence_to_kruzkov_entropy_solution`, together with
$f \in C^1(\mathbb{R})$ and $u_0 \in L^\infty(\mathbb{R})$, Kružkov uniqueness
(`TauCeti.PDE.kruzkov1D_uniqueness_ae`) implies that the **entire** sequence of reconstructed
FQNM solutions converges in $L^1([-R, R])$ at every time $t \ge 0$ and in
$L^1((0, T] \times [-R, R])$ on every compact space-time cylinder to the unique global Kružkov
entropy solution $u$. -/
theorem fqnm_convergence_full_sequence
    {f fPos fNeg : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsplit : IsMonotoneFluxSplitting f fPos fNeg)
    {α : ℝ} (hα : 0 ≤ α)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    {dx dt δ : ℕ → ℝ} (hdx : ∀ m, 0 < dx m) (hdt : ∀ m, 0 < dt m) (hδ : ∀ m, 0 < δ m)
    {lam : ℝ} (hlam : 0 < lam) (hdt_eq : ∀ m, dt m = lam * dx m)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hδ_dx_lim : Tendsto (fun m ↦ δ m / dx m) atTop (𝓝 0))
    (hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop)
    (hcfl : ∀ m, HasDiscreteCFLSlope (transferPos fPos (dt m) (dx m) (δ m))
      (transferNeg fNeg (dt m) (dx m) (δ m)))
    (q₀ : ∀ m, ZMod (N m) → ℤ)
    {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ M)
    (hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ V)
    {u₀ : ℝ → ℝ} (hu₀_top : MemLp u₀ ⊤ volume)
    (hu₀_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField (dt m) (dx m) (δ m)
          (countFlux (transferPos fPos (dt m) (dx m) (δ m))
            (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m) 0 x - u₀ x|)
        atTop (𝓝 0)) :
    ∃ u : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u ∧
      (∀ w : ℝ → ℝ → ℝ, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ w →
        ∀ t : ℝ, 0 ≤ t → w t =ᵐ[volume] u t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
        Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos fPos (dt m) (dx m) (δ m))
              (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m) t x - u t x|)
          atTop (𝓝 0)) ∧
      (∀ T R : ℝ, 0 < T → 0 < R →
        Tendsto (fun m ↦ ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos fPos (dt m) (dx m) (δ m))
              (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m) p.1 p.2 - u p.1 p.2|)
          atTop (𝓝 0)) := by
  have hu₀_loc : LocallyIntegrable u₀ volume := locallyIntegrable_of_memLp_top hu₀_top
  let uSeq : ℕ → ℝ → ℝ → ℝ := fun m ↦
    fqnmSpaceTimeField (dt m) (dx m) (δ m)
      (countFlux (transferPos fPos (dt m) (dx m) (δ m))
        (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m)
  obtain ⟨_, u, _, hu_sol, hu_bd, _, _, _⟩ :=
    fqnm_convergence_to_kruzkov_entropy_solution hsplit hα hlipPos hlipNeg hdx hdt hδ hlam
      hdt_eq hdx_lim hδ_dx_lim hper_lim hcfl q₀ hM0 hV0 hM_init hV_init hu₀_loc hu₀_lim
  have huniq : ∀ w : ℝ → ℝ → ℝ, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ w →
      ∀ t : ℝ, 0 ≤ t → w t =ᵐ[volume] u t := fun w hw t ht ↦
    TauCeti.PDE.kruzkov1D_uniqueness_ae hf hu₀_top hu_sol hw ht
  have hfull_slice : ∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x|) atTop (𝓝 0) := by
    intro t ht R hR
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hnot_ev : ¬ ∀ᶠ m in atTop, ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x| < ε := by
      intro hev
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
      obtain ⟨m, hm, hge⟩ := hnot N0
      have hnn : 0 ≤ ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x| :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hge
      linarith [hN0 m hm]
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := exists_strictMono_not_lt hnot_ev
    have hNeψ : ∀ k, NeZero ((N ∘ ψ) k) := fun k ↦ inferInstanceAs (NeZero (N (ψ k)))
    obtain ⟨φ, w, _, hw_sol, _, hw_slice, _, _⟩ :=
      fqnm_convergence_to_kruzkov_entropy_solution hsplit hα hlipPos hlipNeg
        (N := N ∘ ψ) (dx := dx ∘ ψ) (dt := dt ∘ ψ) (δ := δ ∘ ψ)
        (fun k ↦ hdx (ψ k)) (fun k ↦ hdt (ψ k)) (fun k ↦ hδ (ψ k))
        hlam (fun k ↦ hdt_eq (ψ k))
        (hdx_lim.comp hψ_mono.tendsto_atTop)
        (hδ_dx_lim.comp hψ_mono.tendsto_atTop)
        (hper_lim.comp hψ_mono.tendsto_atTop)
        (fun k ↦ hcfl (ψ k)) (fun k ↦ q₀ (ψ k))
        hM0 hV0 (fun k ↦ hM_init (ψ k)) (fun k ↦ hV_init (ψ k))
        hu₀_loc (fun R' hR' ↦ (hu₀_lim R' hR').comp hψ_mono.tendsto_atTop)
    have hwu : w t =ᵐ[volume] u t := huniq w hw_sol t ht
    have hcongr : ∀ k : ℕ,
        ∫ x in Set.Icc (-R) R, |uSeq (ψ (φ k)) t x - w t x| =
        ∫ x in Set.Icc (-R) R, |uSeq (ψ (φ k)) t x - u t x| := fun k ↦ by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [hwu] with x hx _
      rw [hx]
    have hlim0 : Tendsto (fun k ↦ ∫ x in Set.Icc (-R) R, |uSeq (ψ (φ k)) t x - u t x|)
        atTop (𝓝 0) := (hw_slice t ht R hR).congr hcongr
    have hev_lt : ∀ᶠ k in atTop, ∫ x in Set.Icc (-R) R, |uSeq (ψ (φ k)) t x - u t x| < ε :=
      (tendsto_order.mp hlim0).2 ε hε
    obtain ⟨k, hk⟩ := hev_lt.exists
    linarith [hψ_ge (φ k)]
  have hfull_st : ∀ T R : ℝ, 0 < T → 0 < R →
      Tendsto (fun m ↦ ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R,
        |uSeq m p.1 p.2 - u p.1 p.2|) atTop (𝓝 0) := by
    intro T R hT hR
    have hu_memLp := hu_sol.memLp_top
    have hmono_m : ∀ m, Monotone (fqnmStep1D (N := N m)
        (countFlux (transferPos fPos (dt m) (dx m) (δ m))
          (transferNeg fNeg (dt m) (dx m) (δ m)))) := fun m ↦
      monotone_fqnmStep1D
        (monotone_transferPos hsplit.2.1 (div_nonneg (hdt m).le (hdx m).le) (hδ m))
        (antitone_transferNeg hsplit.2.2 (div_nonneg (hdt m).le (hdx m).le) (hδ m))
        (hcfl m)
    have huSeq_bd : ∀ m t x, |uSeq m t x| ≤ M := fun m t x ↦ by
      let Mℤ : ℤ := ⌊M / δ m⌋
      have hM_cell : ∀ i : ZMod (N m), |q₀ m i| ≤ Mℤ := fun i ↦ by
        rw [Int.le_floor, le_div_iff₀ (hδ m), mul_comm]
        exact_mod_cast hM_init m i
      refine (fqnmSpaceTimeField_abs_le (hmono_m m) (hδ m).le (dt m) (dx m)
        (q₀ m) hM_cell t x).trans ?_
      have hfl : (Mℤ : ℝ) ≤ M / δ m := Int.floor_le (M / δ m)
      calc
        δ m * (Mℤ : ℝ) ≤ δ m * (M / δ m) := mul_le_mul_of_nonneg_left hfl (hδ m).le
        _ = M := mul_div_cancel₀ M (hδ m).ne'
    have hD_sub : Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono (fun _ hx ↦ hx.1) (Set.subset_univ _)
    have hvol_cyl : volume (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top isCompact_Icc.measure_lt_top
    have hint_cyl : ∀ m, IntegrableOn (fun p : ℝ × ℝ ↦ |uSeq m p.1 p.2 - u p.1 p.2|)
        (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R) volume := fun m ↦ by
      have hmeas_u : AEStronglyMeasurable (Function.uncurry u)
          (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R)) :=
        hu_memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hD_sub le_rfl)
      have hmeas_seq : AEStronglyMeasurable (Function.uncurry (uSeq m))
          (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R)) :=
        (fqnmSpaceTimeField_measurable _ _ _ _ _).aestronglyMeasurable
      refine IntegrableOn.of_bound hvol_cyl (hmeas_seq.sub hmeas_u).norm (2 * M)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (uSeq m p.1 p.2) (u p.1 p.2), huSeq_bd m p.1 p.2, hu_bd p.1 p.2]
    have hprod_eq : ∀ m,
        ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R, |uSeq m p.1 p.2 - u p.1 p.2| =
        ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x| := fun m ↦ by
      simpa [Measure.volume_eq_prod] using
        (setIntegral_prod (f := fun p : ℝ × ℝ ↦ |uSeq m p.1 p.2 - u p.1 p.2|)
          (μ := volume) (ν := volume) (s := Set.Ioc (0 : ℝ) T) (t := Set.Icc (-R) R)
          (by simpa [Measure.volume_eq_prod] using hint_cyl m))
    simp_rw [hprod_eq]
    have hlim_zero : Tendsto (fun m ↦ ∫ t in Set.Ioc (0 : ℝ) T,
        ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x|)
        atTop (𝓝 (∫ _t in Set.Ioc (0 : ℝ) T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * R) * (2 * M)) ?_
        (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
      · intro m
        have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |uSeq m p.1 p.2 - u p.1 p.2|)
            ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.Icc (-R) R))) := by
          rw [Measure.prod_restrict]
          simpa [IntegrableOn, Measure.volume_eq_prod] using hint_cyl m
        exact hint_prod.integral_prod_left.aestronglyMeasurable
      · intro m
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_mem
        rw [Real.norm_eq_abs,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
        have hint_u_t : IntegrableOn (u t) (Set.Icc (-R) R) volume :=
          (hu_sol.locallyIntegrable ht_mem.1.le).integrableOn_isCompact isCompact_Icc
        have hint_s_t : IntegrableOn (uSeq m t) (Set.Icc (-R) R) volume :=
          IntegrableOn.of_bound isCompact_Icc.measure_lt_top
            ((fqnmSpaceTimeField_measurable _ _ _ _ _).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact huSeq_bd m t x)
        have hle : ∫ x in Set.Icc (-R) R, |uSeq m t x - u t x| ≤
            ∫ _x in Set.Icc (-R) R, (2 * M) := by
          refine setIntegral_mono_on (hint_s_t.sub hint_u_t).norm
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc fun x _ ↦ ?_
          linarith [abs_sub (uSeq m t x) (u t x), huSeq_bd m t x, hu_bd t x]
        refine hle.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
        have h2R : 0 ≤ R - -R := by linarith
        rw [ENNReal.toReal_ofReal h2R]
        ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hfull_slice t ht.1.le R hR
    simpa using hlim_zero
  exact ⟨u, hu_sol, huniq, hfull_slice, hfull_st⟩

end FullSequenceConvergence

/-! ### 3. Lax–Friedrichs $C^1$ Specialization (Theorem 2.7 Statement) -/

section LaxFriedrichsSpecialization

private lemma abs_sub_le_of_contDiff_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hderiv : ∀ u : ℝ, |deriv f u| ≤ α) (x y : ℝ) :
    |f y - f x| ≤ α * |y - x| := by
  have hdiff : ∀ u ∈ Set.univ, DifferentiableAt ℝ f u := fun u _ ↦
    (hf.differentiable one_ne_zero).differentiableAt
  have hbound : ∀ u ∈ Set.univ, ‖deriv f u‖ ≤ α := fun u _ ↦ by
    rw [Real.norm_eq_abs]; exact hderiv u
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using h

/-- **Theorem 2.7 for Lax–Friedrichs splitting**:
Assume $f \in C^1(\mathbb{R})$ with $|f'(u)| \le \alpha$ for all $u \in \mathbb{R}$, and equip
FQNM with the Lax–Friedrichs flux splitting $f^\pm(u) = \frac{1}{2}(f(u) \pm \alpha u)$. Under
the repaired discrete CFL condition `HasDiscreteCFLSlope`, fixed CFL ratio
$\Delta t_m = \lambda \Delta x_m \to 0$, vanishing quantisation ratio $\delta_m / \Delta x_m \to 0$,
expanding periodic domain $N_m \Delta x_m \to \infty$, uniform initial $L^\infty$ and BV bounds,
and $L^1_{\mathrm{loc}}$ approximation of $u_0 \in L^\infty(\mathbb{R})$, the entire sequence of
reconstructed FQNM solutions converges in $L^1_{\mathrm{loc}}$ to the unique global Kružkov
entropy solution of $\partial_t u + \partial_x f(u) = 0$. -/
theorem fqnm_laxFriedrichs_convergence_of_contDiff
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {α : ℝ} (hα : 0 ≤ α)
    (hderiv : ∀ u : ℝ, |deriv f u| ≤ α)
    {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    {dx dt δ : ℕ → ℝ} (hdx : ∀ m, 0 < dx m) (hdt : ∀ m, 0 < dt m) (hδ : ∀ m, 0 < δ m)
    {lam : ℝ} (hlam : 0 < lam) (hdt_eq : ∀ m, dt m = lam * dx m)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hδ_dx_lim : Tendsto (fun m ↦ δ m / dx m) atTop (𝓝 0))
    (hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop)
    (hcfl : ∀ m, HasDiscreteCFLSlope
      (transferPos (laxFriedrichsPosFlux f α) (dt m) (dx m) (δ m))
      (transferNeg (laxFriedrichsNegFlux f α) (dt m) (dx m) (δ m)))
    (q₀ : ∀ m, ZMod (N m) → ℤ)
    {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ M)
    (hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ V)
    {u₀ : ℝ → ℝ} (hu₀_top : MemLp u₀ ⊤ volume)
    (hu₀_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField (dt m) (dx m) (δ m)
          (countFlux (transferPos (laxFriedrichsPosFlux f α) (dt m) (dx m) (δ m))
            (transferNeg (laxFriedrichsNegFlux f α) (dt m) (dx m) (δ m)))
          (q₀ m) 0 x - u₀ x|)
        atTop (𝓝 0)) :
    ∃ u : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u ∧
      (∀ w : ℝ → ℝ → ℝ, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ w →
        ∀ t : ℝ, 0 ≤ t → w t =ᵐ[volume] u t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
        Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f α) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f α) (dt m) (dx m) (δ m)))
            (q₀ m) t x - u t x|)
          atTop (𝓝 0)) ∧
      (∀ T R : ℝ, 0 < T → 0 < R →
        Tendsto (fun m ↦ ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f α) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f α) (dt m) (dx m) (δ m)))
            (q₀ m) p.1 p.2 - u p.1 p.2|)
          atTop (𝓝 0)) := by
  have hlipf : ∀ x y : ℝ, |f y - f x| ≤ α * |y - x| :=
    abs_sub_le_of_contDiff_deriv_le hf hderiv
  have hsplit : IsMonotoneFluxSplitting f (laxFriedrichsPosFlux f α) (laxFriedrichsNegFlux f α) :=
    isMonotoneFluxSplitting_laxFriedrichs hlipf
  have hlipPos : ∀ x y : ℝ,
      |laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x| ≤ α * |y - x| := fun x y ↦ by
    have heq : laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x =
        ((f y - f x) + α * (y - x)) / 2 := by
      simp only [laxFriedrichsPosFlux_def]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (f y - f x) (α * (y - x))
    rw [abs_mul, abs_of_nonneg hα] at htri
    linarith [hlipf x y]
  have hlipNeg : ∀ x y : ℝ,
      |laxFriedrichsNegFlux f α y - laxFriedrichsNegFlux f α x| ≤ α * |y - x| := fun x y ↦ by
    have heq : laxFriedrichsNegFlux f α y - laxFriedrichsNegFlux f α x =
        ((f y - f x) - α * (y - x)) / 2 := by
      simp only [laxFriedrichsNegFlux_def]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (f y - f x) (α * (y - x))
    rw [abs_mul, abs_of_nonneg hα] at htri
    linarith [hlipf x y]
  exact fqnm_convergence_full_sequence hf hsplit hα hlipPos hlipNeg hdx hdt hδ hlam hdt_eq
    hdx_lim hδ_dx_lim hper_lim hcfl q₀ hM0 hV0 hM_init hV_init hu₀_top hu₀_lim

end LaxFriedrichsSpecialization

/-! ### 4. Concrete Non-Vacuity Witness (Moving Square-Wave Transport) -/

section NonVacuityWitness

private lemma zmod_val_add_one_lt {K : ℕ} (hK : 1 ≤ K) (i : ZMod (4 * K ^ 2)) :
    ((i + 1).val < K) ↔ (i.val + 1 < K ∨ i.val + 1 = 4 * K ^ 2) := by
  have hN : 0 < 4 * K ^ 2 := by positivity
  have : NeZero (4 * K ^ 2) := ⟨hN.ne'⟩
  have : Fact (1 < 4 * K ^ 2) := ⟨by nlinarith⟩
  have hi : i.val < 4 * K ^ 2 := ZMod.val_lt i
  have hval : (i + 1).val = (i.val + 1) % (4 * K ^ 2) := by
    rw [ZMod.val_add, ZMod.val_one]
  rw [hval]
  by_cases hwrap : i.val + 1 = 4 * K ^ 2
  · rw [hwrap, Nat.mod_self]; simp [show 0 < K by omega]
  · have hlt : i.val + 1 < 4 * K ^ 2 := by omega
    rw [Nat.mod_eq_of_lt hlt]; simp [hwrap]

/-- **Non-vacuity witness for Theorem 2.7 (`fqnm_laxFriedrichs_convergence_of_contDiff`)**:
For linear advection $f(u) = u$ ($\alpha = 1$, CFL ratio $\lambda = 1/2$) and the non-constant
step-pulse initial datum $u_0 = \mathbf{1}_{[0, 1)}$ ($M = 1$, $V = 2$), the explicit grid family
$\Delta x_m = (m + 1)^{-1}$, $\Delta t_m = \frac{1}{2}(m + 1)^{-1}$, $\delta_m = (m + 1)^{-2}$,
$N_m = 4(m + 1)^2$ jointly satisfies every hypothesis of
`fqnm_laxFriedrichs_convergence_of_contDiff`, yielding full-sequence $L^1_{\mathrm{loc}}$
convergence to the unique Kružkov entropy solution. -/
theorem fqnm_convergence_nonvacuity_witness :
    let f : ℝ → ℝ := id
    let u₀ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    let N : ℕ → ℕ := fun m ↦ 4 * (m + 1) ^ 2
    let dx : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
    let dt : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * dx m
    let δ : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2
    let q₀ : ∀ m, ZMod (N m) → ℤ := fun m i ↦
      if i.val < m + 1 then (((m + 1 : ℕ) : ℤ) ^ 2) else 0
    u₀ 0 ≠ u₀ (-1) ∧
    ∃ u : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u ∧
      (∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
        Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)))
            (q₀ m) t x - u t x|)
          atTop (𝓝 0)) := by
  intro f u₀ N dx dt δ q₀
  have : ∀ m, NeZero (N m) := fun m ↦ ⟨by positivity⟩
  have hnonconst : u₀ 0 ≠ u₀ (-1) := by simp [u₀]
  have hf : ContDiff ℝ 1 f := contDiff_id
  have hderiv : ∀ u : ℝ, |deriv f u| ≤ 1 := fun u ↦ by simp [f]
  have hdx : ∀ m, 0 < dx m := fun m ↦ by dsimp only [dx]; positivity
  have hdt : ∀ m, 0 < dt m := fun m ↦ by dsimp only [dt, dx]; positivity
  have hδ : ∀ m, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  have hdx_lim : Tendsto dx atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h.congr fun m ↦ by dsimp only [dx]; push_cast; rfl
  have hδ_dx_lim : Tendsto (fun m ↦ δ m / dx m) atTop (𝓝 0) := by
    refine hdx_lim.congr fun m ↦ ?_
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [δ, dx]
    field_simp [hm]
  have hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop := by
    have heq : (fun m ↦ (N m : ℝ) * dx m) = fun m ↦ 4 * ((m + 1 : ℕ) : ℝ) := by
      ext m
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [N, dx]
      push_cast
      field_simp [hm]
    rw [heq]
    have hnat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hnat
  have hpos_id : ∀ u : ℝ, laxFriedrichsPosFlux f 1 u = u := fun u ↦ by
    simp only [laxFriedrichsPosFlux_def, f, id_eq]; ring
  have hneg_zero : ∀ u : ℝ, laxFriedrichsNegFlux f 1 u = 0 := fun u ↦ by
    simp only [laxFriedrichsNegFlux_def, f, id_eq]; ring
  have hcfl : ∀ m, HasDiscreteCFLSlope
      (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
      (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)) := fun m ↦ by
    refine hasDiscreteCFLSlope_of_right_upwind hneg_zero (hδ m)
      (div_nonneg (hdt m).le (hdx m).le) (α := 1) ?_ ?_
    · intro x y _; rw [hpos_id, hpos_id, one_mul]
    · have hratio : dt m / dx m = 1 / 2 := by
        dsimp only [dt]
        rw [mul_div_cancel_right₀ _ (hdx m).ne']
      rw [hratio]; norm_num
  have hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ 1 := fun m i ↦ by
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [q₀, δ]
    split_ifs
    · push_cast
      rw [abs_of_nonneg (by positivity)]
      have hEq : 1 / ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 = 1 := by field_simp [hm]
      linarith
    · simp
  have hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ 2 := fun m ↦ by
    let K := m + 1
    have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le m)
    have hNm_eq : N m = 4 * K ^ 2 := rfl
    have hKlt : K < N m := by rw [hNm_eq]; nlinarith
    have htv_eq : tvInt (q₀ m) = 2 * ((K : ℤ) ^ 2) := by
      rw [tvInt_def]
      let a : ZMod (N m) := ((K - 1 : ℕ) : ZMod (N m))
      let b : ZMod (N m) := ((N m - 1 : ℕ) : ZMod (N m))
      have ha_val : a.val = K - 1 := ZMod.val_natCast_of_lt (by omega)
      have hb_val : b.val = N m - 1 := ZMod.val_natCast_of_lt (by omega)
      have hab : a ≠ b := fun h ↦ by
        have := congrArg ZMod.val h
        rw [ha_val, hb_val] at this
        omega
      have hterm : ∀ i : ZMod (N m),
          |q₀ m (i + 1) - q₀ m i| = if i = a ∨ i = b then ((K : ℤ) ^ 2) else 0 := by
        intro i
        have hi_lt : i.val < N m := ZMod.val_lt i
        have hstep := zmod_val_add_one_lt hK1 i
        by_cases hia : i = a
        · subst hia
          have h1 : ¬ ((a + 1).val < m + 1) := by
            change ¬ ((a + 1).val < K); rw [hstep, ha_val]; omega
          have h2 : a.val < m + 1 := by change a.val < K; rw [ha_val]; omega
          dsimp only [q₀, K]
          simp only [h1, h2, true_or, ↓reduceIte, zero_sub, abs_neg]
          exact abs_of_nonneg (sq_nonneg ((m + 1 : ℕ) : ℤ))
        · by_cases hib : i = b
          · subst hib
            have h1 : (b + 1).val < m + 1 := by
              change (b + 1).val < K; rw [hstep, hb_val, hNm_eq]; right; omega
            have h2 : ¬ b.val < m + 1 := by change ¬ b.val < K; rw [hb_val]; omega
            dsimp only [q₀, K]
            simp only [h1, h2, or_true, ↓reduceIte, sub_zero]
            exact abs_of_nonneg (sq_nonneg ((m + 1 : ℕ) : ℤ))
          · have hival_ne_a : i.val ≠ K - 1 := fun heq ↦ hia <| by
              apply ZMod.val_injective; rw [ha_val, heq]
            have hival_ne_b : i.val ≠ N m - 1 := fun heq ↦ hib <| by
              apply ZMod.val_injective; rw [hb_val, heq]
            have hival_ne_b' : i.val ≠ 4 * K ^ 2 - 1 := by omega
            have hiff : ((i + 1).val < m + 1) ↔ (i.val < m + 1) := by
              change ((i + 1).val < K) ↔ (i.val < K); rw [hstep]; omega
            have hnotab : ¬ (i = a ∨ i = b) := by tauto
            dsimp only [q₀]
            simp only [hnotab, ↓reduceIte]
            by_cases hiK : i.val < m + 1
            · simp only [hiff.mpr hiK, hiK, ↓reduceIte, sub_self, abs_zero]
            · simp only [show ¬ (i + 1).val < m + 1 from fun h ↦ hiK (hiff.mp h), hiK,
                ↓reduceIte, sub_self, abs_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun i : ZMod (N m) ↦ i = a ∨ i = b) = {a, b} := by
        ext i; simp
      rw [hfilt, Finset.sum_pair hab]
      ring
    rw [htv_eq]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [δ, K]
    push_cast
    have hEq : 1 / ((m : ℝ) + 1) ^ 2 * (2 * ((m : ℝ) + 1) ^ 2) = 2 := by
      field_simp [hm]
    linarith
  have hu₀_top : MemLp u₀ ⊤ volume := by
    have hmeas : Measurable u₀ := measurable_const.indicator measurableSet_Ico
    refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u₀]
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hu₀_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField (dt m) (dx m) (δ m)
          (countFlux (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
            (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)))
          (q₀ m) 0 x - u₀ x|)
        atTop (𝓝 0) := by
    intro R hR
    have hev : ∀ᶠ m in atTop,
        ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)))
            (q₀ m) 0 x - u₀ x| = 0 := by
      refine eventually_atTop.mpr ⟨⌈R⌉₊ + 2, fun m hm ↦ ?_⟩
      let K := m + 1
      have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le m)
      have hNm_eq : N m = 4 * K ^ 2 := rfl
      have hKlt : K < N m := by rw [hNm_eq]; nlinarith
      have hKR : R + 2 ≤ (K : ℝ) := by
        have h1 : (⌈R⌉₊ + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
        dsimp only [K]; push_cast; linarith
      have hpt : ∀ x ∈ Set.Icc (-R) R,
          fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)))
            (q₀ m) 0 x = u₀ x := by
        intro x hx
        rw [fqnmSpaceTimeField_def]
        simp only [max_self, zero_div, Nat.floor_zero, fqnmTraj1D_zero, reconstruct_def]
        let j : ℤ := ⌊x / dx m⌋
        have hj_eq : x / dx m = x * (K : ℝ) := by
          dsimp only [dx, K]; rw [div_div_eq_mul_div, div_one]
        have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
        have hNm_real : (N m : ℝ) = 4 * (K : ℝ) ^ 2 := by rw [hNm_eq]; push_cast; rfl
        by_cases hx01 : x ∈ Set.Ico (0 : ℝ) 1
        · have hj0 : 0 ≤ j := Int.floor_nonneg.mpr (by rw [hj_eq]; exact mul_nonneg hx01.1 hKpos.le)
          have hjK : j < (K : ℤ) := by
            rw [Int.floor_lt, hj_eq]
            have : x * (K : ℝ) < 1 * (K : ℝ) := mul_lt_mul_of_pos_right hx01.2 hKpos
            simpa using this
          have hval : (j : ZMod (N m)).val = j.toNat := by
            have hj_eq_nat : j = (j.toNat : ℤ) := (Int.toNat_of_nonneg hj0).symm
            rw [hj_eq_nat, Int.cast_natCast]
            exact ZMod.val_natCast_of_lt (by omega)
          have hltK : ((⌊x / dx m⌋ : ℤ) : ZMod (N m)).val < m + 1 := by
            change (j : ZMod (N m)).val < m + 1; rw [hval]; omega
          dsimp only [q₀, u₀]
          simp only [hltK, ↓reduceIte, Set.indicator_of_mem hx01]
          have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [δ]; push_cast; field_simp [hm0]
        · have hgeK : ¬ ((⌊x / dx m⌋ : ℤ) : ZMod (N m)).val < m + 1 := by
            change ¬ (j : ZMod (N m)).val < m + 1
            by_cases hx0 : 0 ≤ x
            · have hx1 : 1 ≤ x := by
                by_contra hlt; push Not at hlt; exact hx01 ⟨hx0, hlt⟩
              have hj_ge : (K : ℤ) ≤ j := by
                rw [Int.le_floor, hj_eq]
                have : 1 * (K : ℝ) ≤ x * (K : ℝ) := mul_le_mul_of_nonneg_right hx1 hKpos.le
                simpa using this
              have hj_lt_N : j < (N m : ℤ) := by
                rw [Int.floor_lt, hj_eq, Int.cast_natCast, hNm_real]
                have h1 : x * (K : ℝ) ≤ R * (K : ℝ) := mul_le_mul_of_nonneg_right hx.2 hKpos.le
                have h2 : R * (K : ℝ) < 4 * (K : ℝ) ^ 2 := by nlinarith
                linarith
              have hval : (j : ZMod (N m)).val = j.toNat := by
                have hj_eq_nat : j = (j.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
                rw [hj_eq_nat, Int.cast_natCast]
                exact ZMod.val_natCast_of_lt (by omega)
              rw [hval]; omega
            · push Not at hx0
              have hj_neg : j < 0 := Int.floor_lt.mpr (by
                rw [Int.cast_zero, hj_eq]; exact mul_neg_of_neg_of_pos hx0 hKpos)
              have hj_lb : -((N m : ℤ) - (K : ℤ)) ≤ j := by
                have hfl : x * (K : ℝ) - 1 < (j : ℝ) := by
                  rw [← hj_eq]; exact Int.sub_one_lt_floor _
                have h1 : -R * (K : ℝ) ≤ x * (K : ℝ) :=
                  mul_le_mul_of_nonneg_right hx.1 hKpos.le
                have h2 : -((N m : ℝ) - (K : ℝ)) < -R * (K : ℝ) - 1 := by
                  rw [hNm_real]; nlinarith
                exact_mod_cast (show -((N m : ℝ) - (K : ℝ)) ≤ (j : ℝ) by linarith)
              have hval : (j : ZMod (N m)).val = (j + (N m : ℤ)).toNat := by
                have hcast : (j : ZMod (N m)) = (((j + (N m : ℤ)).toNat : ℕ) : ZMod (N m)) := by
                  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add,
                    Int.cast_natCast, ZMod.natCast_self, add_zero]
                rw [hcast]
                exact ZMod.val_natCast_of_lt (by omega)
              rw [hval]; omega
          dsimp only [q₀, u₀]
          simp only [hgeK, ↓reduceIte, Int.cast_zero, mul_zero, Set.indicator_of_notMem hx01]
      have hzero : ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt m) (dx m) (δ m)
            (countFlux (transferPos (laxFriedrichsPosFlux f 1) (dt m) (dx m) (δ m))
              (transferNeg (laxFriedrichsNegFlux f 1) (dt m) (dx m) (δ m)))
            (q₀ m) 0 x - u₀ x| = ∫ _x in Set.Icc (-R) R, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hpt x hx, sub_self, abs_zero]
      rw [hzero, integral_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
  obtain ⟨u, hu_sol, _, hu_slice, _⟩ :=
    fqnm_laxFriedrichs_convergence_of_contDiff hf zero_le_one hderiv hdx hdt hδ
      (lam := 1 / 2) (by norm_num) (fun _ ↦ rfl) hdx_lim hδ_dx_lim hper_lim hcfl q₀
      zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hM_init hV_init hu₀_top hu₀_lim
  exact ⟨hnonconst, u, hu_sol, hu_slice⟩

end NonVacuityWitness

end Papers.arxiv_2604_06947
