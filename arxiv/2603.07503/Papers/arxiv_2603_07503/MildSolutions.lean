module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cheban, "The Integration of Stepanov
   Remotely Almost Periodic Functions", arXiv:2603.07503, https://arxiv.org/abs/2603.07503.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LocLp
public import PaperLib.MeasureTheory.Function.Stepanov
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Papers.arxiv_2603_07503.DynamicalComparability
public import Papers.arxiv_2603_07503.ShiftSystems
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Identity

/-!
# Mild Solutions of Linear Inhomogeneous Evolution Equations

This module formalizes Section 3.1 of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`):

1. **Local uniform boundedness of $C_0$-semigroups (`lB1`)**:
   - `exists_norm_realOperator_le_on_Icc`: for every $L > 0$, $\|U(r)\| \le C(L)$ on $[0, L]$.
2. **Mild solutions of $x' = A x + f(t)$ (`eqISP1`, `eqISP2`)**:
   - `IsMildSolution` on `TauCeti.Semigroups.StronglyContinuousSemigroup E` and forcing
     `f : LocLp E p T`, together with Bochner integrability of $s \mapsto U(t - s) f(s)$ on
     $[t_0, t]$.
3. **Precompactness and stability of mild solutions (`lISP1`, `corISP1`, `corISP2`)**:
   - Precompactness in $C(T, E)$ of sequences of $Q$-valued mild solutions under precompact
     forcing (`mildSolution_seq_precompact`, Lemma `lISP1`(i)).
   - Closure of mild solutions under limits in $L^p_{\mathrm{loc}}(T, E) \times C(T, E)$
     (`mildSolution_limit_isMildSolution`, Lemma `lISP1`(ii)).
   - Convergence of mild solutions with converging initial data at $t_0$ when either
     $t_0 \le t$ for all $t \in T$ (in particular $T = \mathbb{R}_{\ge 0}, t_0 = 0$) or the
     semigroup is injective on $(0, \infty)$ (`mildSolution_seq_tendsto_of_forall_le`,
     `mildSolution_seq_tendsto_of_injective`, Lemma `lISP1`(iii)), together with a counterexample
     (`not_mildSolution_seq_tendsto_on_real_of_noninjective`) on $T = \mathbb{R}$ when $U$ is not
     injective (`Source discrepancies`).
   - Preservation of Lagrange stability and positive Lagrange stability for compact mild
     solutions and compact primitives (`IsMildSolution.isLagrangeStable`,
     `IsMildSolution.isPosLagrangeStable`, `corISP1`, `corISP2`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_07503

section SemigroupBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Lemma `lB1`**: for any strongly continuous semigroup $S$ on $E$ and any $L \in \mathbb{R}$,
there exists $C > 0$ such that $\|S(r)\| \le C$ for all $r \in [0, L]$. -/
theorem exists_norm_realOperator_le_on_Icc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0 : ℝ) L, ‖S.realOperator r‖ ≤ C := by
  obtain ⟨M, hM1, hM⟩ := S.exists_norm_realOperator_le_on_unitInterval
  set N : ℕ := ⌈L⌉₊ + 1
  have hpow : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → r ≤ (k : ℝ) → ‖S.realOperator r‖ ≤ M ^ k := by
    intro k
    induction k with
    | zero =>
      intro r hr0 hrle
      have hr : r = 0 := by push_cast at hrle; linarith
      rw [hr, S.realOperator_zero]
      exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)).trans (by simp)
    | succ k ih =>
      intro r hr0 hrle
      by_cases hr1 : r ≤ 1
      · exact (hM r hr0 hr1).trans (le_self_pow₀ hM1 (Nat.succ_ne_zero k))
      · push Not at hr1
        have hrsub0 : 0 ≤ r - 1 := by linarith
        have hrsubk : r - 1 ≤ (k : ℝ) := by push_cast at hrle; linarith
        have hsplit : r = (r - 1) + 1 := by ring
        rw [hsplit]
        calc ‖S.realOperator ((r - 1) + 1)‖
            ≤ ‖S.realOperator (r - 1)‖ * ‖S.realOperator 1‖ :=
              S.norm_realOperator_add_le (r - 1) 1 hrsub0 zero_le_one
          _ ≤ M ^ k * M := mul_le_mul (ih (r - 1) hrsub0 hrsubk)
              (hM 1 zero_le_one le_rfl) (norm_nonneg _) (pow_nonneg (by positivity) k)
          _ = M ^ (k + 1) := by rw [pow_succ]
  refine ⟨M ^ N, pow_pos (by positivity) N, fun r hr ↦ hpow N r hr.1 ?_⟩
  exact hr.2.trans ((Nat.le_ceil L).trans (by exact_mod_cast Nat.le_succ _))

end SemigroupBounds

section MildSolutionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

/-- Strong measurability on `Icc a b` of $s \mapsto S(t - s) g(s)$ for a strongly continuous
semigroup $S$ and an `AEStronglyMeasurable` function $g$. -/
lemma aestronglyMeasurable_realOperator_comp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (t a b : T)
    {g : T → E} (hg : AEStronglyMeasurable g ((TimeAxis.measure T).restrict (Icc a b))) :
    AEStronglyMeasurable
      (fun s : T ↦ S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (g s))
      ((TimeAxis.measure T).restrict (Icc a b)) := by
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  rcases hg with ⟨g', ⟨fs, hfs⟩, hg'_eq⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (s : T) ↦
      S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (fs n s)) ?_ ?_
  · intro n
    refine SimpleFunc.induction ?_ ?_ (fs n)
    · intro c A hA
      have hcont : Continuous (fun s : T ↦
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) c) :=
        (S.continuous_realOperator_apply c).comp
          (continuous_const.sub TimeAxis.isClosedEmbedding_toReal.continuous)
      refine (@StronglyMeasurable.piecewise _ _ _ _ _ _ A (Classical.decPred _) hA
        (Continuous.stronglyMeasurable hcont)
        (stronglyMeasurable_const (b := (0 : E)))).aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ A <;> simp [SimpleFunc.piecewise_apply, Set.piecewise, hs]
    · intro ψ₁ ψ₂ _ h1 h2
      exact (h1.add h2).congr (Eventually.of_forall fun s ↦ by simp [map_add])
  · filter_upwards [hg'_eq] with s hs
    rw [hs]
    exact ((S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s)).continuous.tendsto _).comp
      (hfs s)

/-- Bochner integrability on `Icc t₀ t` of $s \mapsto S(t - s) f(s)$ for
$f \in L^p_{\mathrm{loc}}(T, E)$. -/
lemma integrableOn_realOperator_comp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (f : LocLp E p T)
    {t₀ t : T} (ht₀ : t₀ ≤ t) :
    IntegrableOn
      (fun s : T ↦ S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((f.1 : T → E) s))
      (Icc t₀ t) (TimeAxis.measure T) := by
  obtain ⟨C, _, hC⟩ := exists_norm_realOperator_le_on_Icc S
    (TimeAxis.toReal t - TimeAxis.toReal t₀ + 1)
  have hf_int := LocLp.integrableOn_Icc f ht₀
  refine (hf_int.norm.const_mul C).mono'
    (aestronglyMeasurable_realOperator_comp S t t₀ t hf_int.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun s hs ↦ ?_
  have h1 : 0 ≤ TimeAxis.toReal t - TimeAxis.toReal s := by
    have := TimeAxis.toReal_le_toReal.mpr hs.2
    linarith
  have h2 : TimeAxis.toReal t - TimeAxis.toReal s ≤ TimeAxis.toReal t - TimeAxis.toReal t₀ + 1 := by
    have := TimeAxis.toReal_le_toReal.mpr hs.1
    linarith
  calc ‖S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((f.1 : T → E) s)‖
      ≤ ‖S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s)‖ * ‖(f.1 : T → E) s‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖(f.1 : T → E) s‖ :=
        mul_le_mul_of_nonneg_right (hC _ ⟨h1, h2⟩) (norm_nonneg _)

/-- A continuous function $u \in C(T, E)$ is a *mild solution* of $x' = A x + f(t)$ (where $A$
generates the strongly continuous semigroup $S$ and $f \in L^p_{\mathrm{loc}}(T, E)$) if for all
$t_0 \le t$ in $T$,
$$u(t) = S(t - t_0) u(t_0) + \int_{t_0}^t S(t - s) f(s)\,ds$$
(Section 3.1, equations `(eqISP1)`–`(eqISP2)`). -/
def IsMildSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (f : LocLp E p T) (u : C(T, E)) : Prop :=
  ∀ t₀ t : T, t₀ ≤ t →
    u t = S.realOperator (TimeAxis.toReal t - TimeAxis.toReal t₀) (u t₀) +
      ∫ s in Icc t₀ t,
        S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((f.1 : T → E) s)
        ∂(TimeAxis.measure T)

/-- Right-translation preserves mild solutions: if `u` is a mild solution with forcing `f`, then
`continuousMapTranslate h u` is a mild solution with forcing `LocLp.translate h f`. -/
theorem IsMildSolution.translate
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {f : LocLp E p T} {u : C(T, E)} (hu : IsMildSolution S f u) (h : T) :
    IsMildSolution S (LocLp.translate h f) (continuousMapTranslate h u) := by
  intro t₀ t ht₀
  have ht₀h : t₀ + h ≤ t + h := add_le_add_left ht₀ h
  simp only [continuousMapTranslate_apply]
  rw [hu (t₀ + h) (t + h) ht₀h]
  have hdiff : TimeAxis.toReal (t + h) - TimeAxis.toReal (t₀ + h) =
      TimeAxis.toReal t - TimeAxis.toReal t₀ := by
    rw [TimeAxis.toReal_add, TimeAxis.toReal_add]; ring
  rw [hdiff]
  congr 1
  have hae : (fun s : T ↦ S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s)
      (((LocLp.translate h f).1 : T → E) s)) =ᵐ[(TimeAxis.measure T).restrict (Icc t₀ t)]
      fun s : T ↦ S.realOperator (TimeAxis.toReal (t + h) - TimeAxis.toReal (s + h))
        ((f.1 : T → E) (s + h)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [LocLp.coeFn_translate h f] with s hs _
    rw [hs, TimeAxis.toReal_add, TimeAxis.toReal_add]
    ring_nf
  rw [integral_congr_ae hae, ← TimeAxis.map_restrict_Icc_add ht₀ h,
    integral_map (measurable_add_const h).aemeasurable]
  rw [TimeAxis.map_restrict_Icc_add ht₀ h]
  exact (integrableOn_realOperator_comp S f ht₀h).aestronglyMeasurable

omit [CompleteSpace E] in
/-- For the identity semigroup $S = \mathrm{id}$ ($A = 0$), $u \in C(T, E)$ is a mild solution of
$x' = f(t)$ if and only if $u(t) = u(0) + \int_0^t f(s)\,ds$ for all $t \in T$. -/
theorem isMildSolution_id_iff_primitive (f : LocLp E p T) (u : C(T, E)) :
    IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) f u ↔
      ∀ t : T, u t = u 0 + LocLp.intervalIntegral f 0 t := by
  have hid : ∀ (r : ℝ) (x : E),
      (TauCeti.Semigroups.StronglyContinuousSemigroup.id E).realOperator r x = x := by
    intro r x
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]
  refine ⟨fun hu t ↦ ?_, fun hprim t₀ t ht₀ ↦ ?_⟩
  · rcases le_total (0 : T) t with ht | ht
    · have h := hu 0 t ht
      simpa [hid, LocLp.intervalIntegral_of_le (f := f) ht] using h
    · have h := hu t 0 ht
      simp only [hid] at h
      have hint : ∫ s in Icc t 0, (f.1 : T → E) s ∂(TimeAxis.measure T) =
          -LocLp.intervalIntegral f 0 t := by
        rw [LocLp.intervalIntegral_symm (f := f) t 0, neg_neg,
          LocLp.intervalIntegral_of_le (f := f) ht]
      rw [hint] at h
      calc u t = u t + (-LocLp.intervalIntegral f 0 t) + LocLp.intervalIntegral f 0 t := by abel
        _ = u 0 + LocLp.intervalIntegral f 0 t := by rw [← h]
  · simp only [hid]
    have h1 := hprim t
    have h0 := hprim t₀
    have hadj := LocLp.intervalIntegral_add_adjacent f 0 t₀ t
    rw [LocLp.intervalIntegral_of_le (f := f) ht₀] at hadj
    calc u t = u 0 + LocLp.intervalIntegral f 0 t := h1
      _ = u 0 + (LocLp.intervalIntegral f 0 t₀ +
            ∫ s in Icc t₀ t, (f.1 : T → E) s ∂(TimeAxis.measure T)) := by rw [← hadj]
      _ = u t₀ + ∫ s in Icc t₀ t, (f.1 : T → E) s ∂(TimeAxis.measure T) := by rw [h0]; abel

end MildSolutionDefs

section MildSolutionStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma integral_norm_Icc_le_seminorm (h : LocLp E p T) {a b : T} (hab : a ≤ b)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hsub : Icc a b ⊆ TimeAxis.box T ℓ) :
    ∫ s in Icc a b, ‖(h.1 : T → E) s‖ ∂(TimeAxis.measure T) ≤
      (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) * LocLp.seminorm ℓ hℓ h := by
  let hNormFn : T →ₘ[TimeAxis.measure T] ℝ :=
    AEEqFun.mk (fun s : T ↦ ‖(h.1 : T → E) s‖) h.1.aestronglyMeasurable.norm
  have hNorm_ae : (hNormFn : T → ℝ) =ᵐ[TimeAxis.measure T] fun s : T ↦ ‖(h.1 : T → E) s‖ :=
    AEEqFun.coeFn_mk _ _
  let hNorm : LocLp ℝ p T := ⟨hNormFn, fun ℓ' hℓ' ↦ by
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hNorm_ae),
      eLpNorm_norm (h.1 : T → E) h.1.aestronglyMeasurable.restrict]
    exact h.2 ℓ' hℓ'⟩
  have heq_int : ∫ s in Icc a b, ‖(h.1 : T → E) s‖ ∂(TimeAxis.measure T) =
      LocLp.intervalIntegral hNorm a b := by
    rw [LocLp.intervalIntegral_of_le hNorm hab]
    exact integral_congr_ae (ae_restrict_of_ae hNorm_ae.symm)
  have heq_sem : LocLp.seminorm ℓ hℓ hNorm = LocLp.seminorm ℓ hℓ h := by
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨LocLp.one_le_ofReal_p⟩
    rw [LocLp.seminorm_def, LocLp.seminorm_def, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (LocLp.coeFn_restrictBox ℓ hℓ hNorm),
      eLpNorm_congr_ae (LocLp.coeFn_restrictBox ℓ hℓ h),
      eLpNorm_congr_ae (ae_restrict_of_ae hNorm_ae),
      eLpNorm_norm (h.1 : T → E) h.1.aestronglyMeasurable.restrict]
  have hhol := LocLp.norm_intervalIntegral_le_seminorm hNorm hab hℓ hsub
  have hnonneg : 0 ≤ LocLp.intervalIntegral hNorm a b := by
    rw [← heq_int]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg, heq_sem] at hhol
  rwa [heq_int]

/-- Core variation-of-constants difference bound `(eqISP6)` on `Icc a b ⊆ TimeAxis.box T ℓ` for
arbitrary initial values `x₀, y₀ : E` and forcings `f, g : LocLp E p T`. -/
lemma exists_const_norm_mildFormula_sub_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (a b : T) (hab : a ≤ b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x₀ y₀ : E) (f g : LocLp E p T) {ℓ : ℝ} (hℓ : 0 < ℓ),
      Icc a b ⊆ TimeAxis.box T ℓ → ∀ t ∈ Icc a b,
        ‖(S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) x₀ +
            ∫ s in Icc a t,
              S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((f.1 : T → E) s)
              ∂(TimeAxis.measure T)) -
          (S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) y₀ +
            ∫ s in Icc a t,
              S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((g.1 : T → E) s)
              ∂(TimeAxis.measure T))‖ ≤
          M * (‖x₀ - y₀‖ + LocLp.seminorm ℓ hℓ (f - g)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hba0 : 0 ≤ TimeAxis.toReal b - TimeAxis.toReal a := by
    have := TimeAxis.toReal_le_toReal.mpr hab; linarith
  obtain ⟨C, hCpos, hC⟩ := exists_norm_realOperator_le_on_Icc S
    (TimeAxis.toReal b - TimeAxis.toReal a + 1)
  let M : ℝ := C * (1 + (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p))
  have hMpos : 0 < M := by positivity
  refine ⟨M, hMpos, fun x₀ y₀ f g {ℓ} hℓ hsub t ht ↦ ?_⟩
  have hdiff :
      (S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) x₀ +
        ∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((f.1 : T → E) s)
          ∂(TimeAxis.measure T)) -
      (S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) y₀ +
        ∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((g.1 : T → E) s)
          ∂(TimeAxis.measure T)) =
      S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) (x₀ - y₀) +
        ∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s)
            (((f - g).1 : T → E) s) ∂(TimeAxis.measure T) := by
    rw [add_sub_add_comm, ← map_sub,
      ← integral_sub (integrableOn_realOperator_comp S f ht.1)
        (integrableOn_realOperator_comp S g ht.1)]
    congr 1
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [AEEqFun.coeFn_sub f.1 g.1] with s hs _
    change S.realOperator _ ((f.1 : T → E) s) - S.realOperator _ ((g.1 : T → E) s) =
      S.realOperator _ ((f.1 - g.1 : T →ₘ[TimeAxis.measure T] E) s)
    rw [hs, Pi.sub_apply, map_sub]
  rw [hdiff]
  have hterm1 : ‖S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) (x₀ - y₀)‖ ≤
      C * ‖x₀ - y₀‖ := by
    have hr0 : 0 ≤ TimeAxis.toReal t - TimeAxis.toReal a := by
      have := TimeAxis.toReal_le_toReal.mpr ht.1; linarith
    have hr1 : TimeAxis.toReal t - TimeAxis.toReal a ≤
        TimeAxis.toReal b - TimeAxis.toReal a + 1 := by
      have := TimeAxis.toReal_le_toReal.mpr ht.2; linarith
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ ⟨hr0, hr1⟩) (norm_nonneg _))
  have hterm2 : ‖∫ s in Icc a t,
      S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f - g).1 : T → E) s)
      ∂(TimeAxis.measure T)‖ ≤
      C * ((TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) *
        LocLp.seminorm ℓ hℓ (f - g)) := by
    have hint_bnd : ‖∫ s in Icc a t,
        S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f - g).1 : T → E) s)
        ∂(TimeAxis.measure T)‖ ≤
        ∫ s in Icc a t, C * ‖((f - g).1 : T → E) s‖ ∂(TimeAxis.measure T) := by
      refine norm_integral_le_of_norm_le
        ((LocLp.integrableOn_Icc (f - g) ht.1).norm.const_mul C) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hr0 : 0 ≤ TimeAxis.toReal t - TimeAxis.toReal s := by
        have := TimeAxis.toReal_le_toReal.mpr hs.2; linarith
      have hr1 : TimeAxis.toReal t - TimeAxis.toReal s ≤
          TimeAxis.toReal b - TimeAxis.toReal a + 1 := by
        have h1 := TimeAxis.toReal_le_toReal.mpr ht.2
        have h2 := TimeAxis.toReal_le_toReal.mpr hs.1
        linarith
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ ⟨hr0, hr1⟩) (norm_nonneg _))
    have hsub_at : Icc a t ⊆ TimeAxis.box T ℓ :=
      (Icc_subset_Icc_right ht.2).trans hsub
    have hhol := integral_norm_Icc_le_seminorm (f - g) ht.1 hℓ hsub_at
    have hlen : (TimeAxis.toReal t - TimeAxis.toReal a) ^ (1 - 1 / p) ≤
        (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) := by
      refine Real.rpow_le_rpow ?_ ?_ ?_
      · have := TimeAxis.toReal_le_toReal.mpr ht.1; linarith
      · have := TimeAxis.toReal_le_toReal.mpr ht.2; linarith
      · rw [sub_nonneg]; exact (div_le_one hp_pos).mpr Fact.out
    calc ‖∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f - g).1 : T → E) s)
          ∂(TimeAxis.measure T)‖
        ≤ C * ∫ s in Icc a t, ‖((f - g).1 : T → E) s‖ ∂(TimeAxis.measure T) := by
          rw [← integral_const_mul]; exact hint_bnd
      _ ≤ C * ((TimeAxis.toReal t - TimeAxis.toReal a) ^ (1 - 1 / p) *
            LocLp.seminorm ℓ hℓ (f - g)) :=
          mul_le_mul_of_nonneg_left hhol hCpos.le
      _ ≤ C * ((TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) *
            LocLp.seminorm ℓ hℓ (f - g)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlen (LocLp.seminorm_nonneg _ _ _)) hCpos.le
  calc ‖S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) (x₀ - y₀) +
        ∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f - g).1 : T → E) s)
          ∂(TimeAxis.measure T)‖
      ≤ ‖S.realOperator (TimeAxis.toReal t - TimeAxis.toReal a) (x₀ - y₀)‖ +
        ‖∫ s in Icc a t,
          S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f - g).1 : T → E) s)
          ∂(TimeAxis.measure T)‖ := norm_add_le _ _
    _ ≤ C * ‖x₀ - y₀‖ + C * ((TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) *
          LocLp.seminorm ℓ hℓ (f - g)) := add_le_add hterm1 hterm2
    _ ≤ M * (‖x₀ - y₀‖ + LocLp.seminorm ℓ hℓ (f - g)) := by
        dsimp [M]
        have h1 : 0 ≤ ‖x₀ - y₀‖ := norm_nonneg _
        have h2 : 0 ≤ LocLp.seminorm ℓ hℓ (f - g) := LocLp.seminorm_nonneg _ _ _
        have h3 : 0 ≤ (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) :=
          Real.rpow_nonneg hba0 _
        have hnonneg : 0 ≤ C * (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) * ‖x₀ - y₀‖ +
            C * LocLp.seminorm ℓ hℓ (f - g) := by positivity
        have hid : C * (1 + (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p)) *
            (‖x₀ - y₀‖ + LocLp.seminorm ℓ hℓ (f - g)) =
            (C * ‖x₀ - y₀‖ + C * ((TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) *
              LocLp.seminorm ℓ hℓ (f - g))) +
            (C * (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) * ‖x₀ - y₀‖ +
              C * LocLp.seminorm ℓ hℓ (f - g)) := by ring
        rw [hid]
        exact le_add_of_nonneg_right hnonneg

/-- Uniform estimate `(eqISP6)` for mild solutions on `Icc a b ⊆ TimeAxis.box T ℓ`. -/
lemma exists_const_norm_sub_le_on_Icc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (a b : T) (hab : a ≤ b) :
    ∃ M : ℝ, 0 < M ∧ ∀ {f g : LocLp E p T} {u v : C(T, E)},
      IsMildSolution S f u → IsMildSolution S g v →
      ∀ {ℓ : ℝ} (hℓ : 0 < ℓ), Icc a b ⊆ TimeAxis.box T ℓ →
      ∀ t ∈ Icc a b,
        ‖u t - v t‖ ≤ M * (‖u a - v a‖ + LocLp.seminorm ℓ hℓ (f - g)) := by
  obtain ⟨M, hMpos, hM⟩ := exists_const_norm_mildFormula_sub_le (p := p) S a b hab
  refine ⟨M, hMpos, fun {f g u v} hu hv {ℓ} hℓ hsub t ht ↦ ?_⟩
  rw [hu a t ht.1, hv a t ht.1]
  exact hM (u a) (v a) f g hℓ hsub t ht

/-- Every compact subset $K \subseteq T$ is contained in `TimeAxis.box T ℓ` for some $\ell > 0$. -/
lemma exists_box_superset_of_isCompact {K : Set T} (hK : IsCompact K) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ K ⊆ TimeAxis.box T ℓ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (hK.image TimeAxis.isClosedEmbedding_toReal.continuous).isBounded
  refine ⟨max R 1, by positivity, fun t ht ↦ ?_⟩
  rw [TimeAxis.mem_box]
  exact (hR (TimeAxis.toReal t) ⟨t, ht, rfl⟩).trans (le_max_left R 1)

omit [NormedSpace ℝ E] [CompleteSpace E] [Fact (1 ≤ p)] in
/-- Convergence in `C(T, E)` for `[TimeAxis T]` is equivalent to uniform convergence on every
box `TimeAxis.box T ℓ` ($\ell > 0$). -/
theorem tendsto_continuousMap_iff_forall_box {ι : Type*} {l : Filter ι}
    {u : ι → C(T, E)} {uLim : C(T, E)} :
    Tendsto u l (𝓝 uLim) ↔
      ∀ ℓ : ℝ, 0 < ℓ → TendstoUniformlyOn (fun i (t : T) ↦ u i t) uLim l (TimeAxis.box T ℓ) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  refine ⟨fun h ℓ hℓ ↦ h (TimeAxis.box T ℓ) (TimeAxis.isCompact_box ℓ), fun h K hK ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hsub⟩ := exists_box_superset_of_isCompact (T := T) hK
  exact (h ℓ hℓ).mono hsub

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
/-- Completeness criterion in `C(T, E)` for `[TimeAxis T]`: a sequence `u : ℕ → C(T, E)` that is
uniformly Cauchy on every box `TimeAxis.box T ((N : ℝ) + 1)` converges in `C(T, E)`. -/
lemma exists_tendsto_of_uniformCauchy_box {u : ℕ → C(T, E)}
    (hcau : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K,
      ∀ t ∈ TimeAxis.box T ((N : ℝ) + 1), ‖u m t - u n t‖ < ε) :
    ∃ uLim : C(T, E), Tendsto u atTop (𝓝 uLim) := by
  have : LocallyCompactSpace T := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
  have hpt_cau : ∀ t : T, CauchySeq (fun n ↦ u n t) := by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge |TimeAxis.toReal t|
    obtain ⟨K, hK⟩ := hcau N ε hε
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine hK m hm n hn t ?_
    rw [TimeAxis.mem_box]
    linarith
  let g₀ : T → E := fun t ↦ limUnder atTop (fun n ↦ u n t)
  have hg₀_lim : ∀ t : T, Tendsto (fun n ↦ u n t) atTop (𝓝 (g₀ t)) :=
    fun t ↦ (hpt_cau t).tendsto_limUnder
  have hunif_nat : ∀ N : ℕ,
      TendstoUniformlyOn (fun n (t : T) ↦ u n t) g₀ atTop (TimeAxis.box T ((N : ℝ) + 1)) := by
    intro N
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hcau N (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨K, fun n hn t ht ↦ ?_⟩
    have hle : dist (g₀ t) (u n t) ≤ ε / 2 := by
      have hdist_lim : Tendsto (fun m ↦ dist (u m t) (u n t)) atTop (𝓝 (dist (g₀ t) (u n t))) :=
        (hg₀_lim t).dist tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hdist_lim tendsto_const_nhds ?_
      filter_upwards [eventually_ge_atTop K] with m hm
      rw [dist_eq_norm]
      exact (hK m hm n hn t ht).le
    exact hle.trans_lt (half_lt_self hε)
  have hunif_box : ∀ ℓ : ℝ, 0 < ℓ →
      TendstoUniformlyOn (fun n (t : T) ↦ u n t) g₀ atTop (TimeAxis.box T ℓ) := by
    intro ℓ hℓ
    obtain ⟨N, hN⟩ := exists_nat_ge ℓ
    exact (hunif_nat N).mono (TimeAxis.box_mono (hN.trans (by linarith)))
  have hg₀_cont : Continuous g₀ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨N, hN⟩ := exists_nat_ge |TimeAxis.toReal t₀|
    have hcontOn : ContinuousOn g₀ (TimeAxis.box T ((N : ℝ) + 1)) :=
      (hunif_nat N).continuousOn
        ((Filter.Eventually.of_forall fun n ↦ (u n).continuous.continuousOn).frequently)
    have hnhds : TimeAxis.box T ((N : ℝ) + 1) ∈ 𝓝 t₀ := by
      have hopen : IsOpen {t : T | |TimeAxis.toReal t| < (N : ℝ) + 1} :=
        isOpen_lt (continuous_abs.comp TimeAxis.isClosedEmbedding_toReal.continuous)
          continuous_const
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun t ht ↦ ?_
      · change |TimeAxis.toReal t₀| < (N : ℝ) + 1
        linarith
      · rw [TimeAxis.mem_box]
        exact le_of_lt ht
    exact hcontOn.continuousAt hnhds
  refine ⟨⟨g₀, hg₀_cont⟩, tendsto_continuousMap_iff_forall_box.mpr hunif_box⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [Fact (1 ≤ p)] in
/-- Precompactness criterion in `C(T, E)`: if `Q ⊆ E` is compact, `g : ι → C(T, E)` takes values
in `Q`, and every sequence `n ↦ g (idx n)` has a convergent subsequence in `C(T, E)`, then
`closure (range g)` is compact in `C(T, E)`. -/
lemma isCompact_closure_range_of_subseq_tendsto
    {ι : Type*} {Q : Set E} (hQ : IsCompact Q) {g : ι → C(T, E)}
    (hgQ : ∀ (i : ι) (t : T), g i t ∈ Q)
    (hsub : ∀ idx : ℕ → ι, ∃ (θ : ℕ → ℕ) (gLim : C(T, E)),
      StrictMono θ ∧ Tendsto (fun k ↦ g (idx (θ k))) atTop (𝓝 gLim)) :
    IsCompact (closure (range g)) := by
  have : LocallyCompactSpace T := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  let Φ : ι → C(T, Q) := fun i ↦ ⟨fun t ↦ ⟨g i t, hgQ i t⟩, (g i).continuous.subtype_mk _⟩
  have hQ_comp : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let mQ : MetricSpace C(T, Q) := UniformSpace.metricSpace C(T, Q)
  have hΦ_cpt : IsCompact (closure (range Φ)) := by
    rw [isCompact_iff_isSeqCompact]
    intro u hu
    have hex : ∀ k : ℕ, ∃ i : ι, dist (Φ i) (u k) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨w, hw_ball, i, rfl⟩ := mem_closure_iff_nhds.mp (hu k) _
        (Metric.ball_mem_nhds (u k) hk_pos)
      exact ⟨i, hw_ball⟩
    choose idx hidx using hex
    obtain ⟨θ, gLim, hθ_mono, hgLim⟩ := hsub idx
    have hgLimQ : ∀ t : T, gLim t ∈ Q := fun t ↦
      hQ.isClosed.mem_of_tendsto ((continuous_eval_const t).continuousAt.tendsto.comp hgLim)
        (Eventually.of_forall fun k ↦ hgQ (idx (θ k)) t)
    let gLim_sub : C(T, Q) := ⟨fun t ↦ ⟨gLim t, hgLimQ t⟩, gLim.continuous.subtype_mk _⟩
    have hΦ_sub : Tendsto (fun k ↦ Φ (idx (θ k))) atTop (𝓝 gLim_sub) := by
      rw [ContinuousMap.tendsto_nhds_compactOpen] at hgLim ⊢
      intro K hK U hU hmaps
      rcases isOpen_induced_iff.mp hU with ⟨W, hWopen, rfl⟩
      have hev := hgLim K hK W hWopen fun t ht ↦ hmaps ht
      filter_upwards [hev] with k hk t ht
      exact hk ht
    refine ⟨gLim_sub, mem_closure_of_tendsto hΦ_sub (Eventually.of_forall fun k ↦ mem_range_self _),
      θ, hθ_mono, ?_⟩
    rw [Metric.tendsto_atTop] at hΦ_sub ⊢
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hΦ_sub (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : dist (Φ (idx (θ k))) gLim_sub < ε / 2 := hK₁ k ((le_max_left _ _).trans hk)
    have h2 : dist (u (θ k)) (Φ (idx (θ k))) < ε / 2 := by
      rw [dist_comm]
      refine (hidx (θ k)).trans ?_
      have hkk : (K₂ : ℝ) ≤ (θ k : ℝ) := by
        exact_mod_cast ((le_max_right K₁ K₂).trans hk).trans (hθ_mono.id_le k)
      have hlt : 2 / ε < (θ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hlt
      linarith
    exact (dist_triangle (u (θ k)) (Φ (idx (θ k))) gLim_sub).trans_lt (by linarith)
  let emb : C(T, Q) → C(T, E) := fun h ↦
    ⟨fun t ↦ (h t).1, continuous_subtype_val.comp h.continuous⟩
  have hemb_cont : Continuous emb :=
    ContinuousMap.continuous_postcomp ⟨Subtype.val, continuous_subtype_val⟩
  have hsub_img : range g ⊆ emb '' closure (range Φ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Φ i, subset_closure (mem_range_self i), by ext t; rfl⟩
  exact (hΦ_cpt.image hemb_cont).of_isClosed_subset isClosed_closure
    (closure_minimal hsub_img (hΦ_cpt.image hemb_cont).isClosed)

private noncomputable def chooseSubseq {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : Set α} (hK : IsCompact K)
    (y : ℕ → α) (hy : ∀ n, y n ∈ K) :
    {θ : ℕ → ℕ // StrictMono θ ∧ ∃ z ∈ K, Tendsto (fun n ↦ y (θ n)) atTop (𝓝 z)} :=
  have hex : ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ z ∈ K, Tendsto (fun n ↦ y (θ n)) atTop (𝓝 z) := by
    obtain ⟨z, hz, θ, hθ, hlim⟩ := hK.tendsto_subseq hy
    exact ⟨θ, hθ, z, hz, hlim⟩
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def diagonalSubseq {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : ℕ → Set α} (hK : ∀ k, IsCompact (K k))
    (x : ℕ → ℕ → α) (hx : ∀ k n, x k n ∈ K k) :
    ℕ → {ψ : ℕ → ℕ // StrictMono ψ}
  | 0 => ⟨id, strictMono_id⟩
  | k + 1 =>
    let prev := diagonalSubseq hK x hx k
    let step := chooseSubseq (hK k) (fun n ↦ x k (prev.1 n)) (fun n ↦ hx k (prev.1 n))
    ⟨prev.1 ∘ step.1, prev.2.comp step.2.1⟩

private lemma exists_subseq_forall_tendsto {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : ℕ → Set α} (hK : ∀ k, IsCompact (K k))
    (x : ℕ → ℕ → α) (hx : ∀ k n, x k n ∈ K k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ z ∈ K k, Tendsto (fun n ↦ x k (φ n)) atTop (𝓝 z) := by
  let tower := diagonalSubseq hK x hx
  have htower_conv : ∀ k : ℕ, ∃ z ∈ K k, Tendsto (fun n ↦ x k ((tower (k + 1)).1 n)) atTop (𝓝 z) :=
    fun k ↦ (chooseSubseq (hK k) (fun n ↦ x k ((tower k).1 n))
      (fun n ↦ hx k ((tower k).1 n))).2.2
  have htower_sub : ∀ a b : ℕ, a ≤ b → ∃ η : ℕ → ℕ, StrictMono η ∧
      (tower b).1 = (tower a).1 ∘ η := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m hm ih =>
      obtain ⟨η, hη, heq⟩ := ih
      let step := chooseSubseq (hK m) (fun n ↦ x m ((tower m).1 n))
        (fun n ↦ hx m ((tower m).1 n))
      refine ⟨η ∘ step.1, hη.comp step.2.1, ?_⟩
      ext n
      change (tower m).1 (step.1 n) = (tower a).1 (η (step.1 n))
      rw [congrFun heq (step.1 n), Function.comp_apply]
  let diag : ℕ → ℕ := fun n ↦ (tower n).1 n
  have hdiag_mono : StrictMono diag := by
    intro m n hmn
    obtain ⟨η, hη, heq⟩ := htower_sub (m + 1) n (Nat.succ_le_of_lt hmn)
    let step := chooseSubseq (hK m) (fun n ↦ x m ((tower m).1 n))
      (fun n ↦ hx m ((tower m).1 n))
    have hlt1 : (tower m).1 m < (tower (m + 1)).1 (m + 1) := by
      change (tower m).1 m < (tower m).1 (step.1 (m + 1))
      exact (tower m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (step.2.1.id_le (m + 1)))
    have hle2 : (tower (m + 1)).1 (m + 1) ≤ (tower n).1 n := by
      rw [heq, Function.comp_apply]
      exact (tower (m + 1)).2.monotone (le_trans (Nat.succ_le_of_lt hmn) (hη.id_le n))
    exact lt_of_lt_of_le hlt1 hle2
  refine ⟨diag, hdiag_mono, fun k ↦ ?_⟩
  obtain ⟨z, hz, hlim⟩ := htower_conv k
  refine ⟨z, hz, ?_⟩
  have htail : ∀ n ≥ k + 1, ∃ m ≥ n, diag n = (tower (k + 1)).1 m := by
    intro n hn
    obtain ⟨η, hη, heq⟩ := htower_sub (k + 1) n hn
    exact ⟨η n, hη.id_le n, congrFun heq n⟩
  rw [tendsto_nhds] at hlim ⊢
  intro U hU hzU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim U hU hzU)
  refine eventually_atTop.mpr ⟨max N (k + 1), fun n hn ↦ ?_⟩
  obtain ⟨m, hm, heq⟩ := htail n ((le_max_right N (k + 1)).trans hn)
  dsimp only
  rw [heq]
  exact hN m (((le_max_left N (k + 1)).trans hn).trans hm)

/-- Every subsequence `n ↦ φ (ψ n)` of $Q$-valued mild solutions under precompact forcing has a
further subsequence converging in `C(T, E)`. -/
lemma mildSolution_subseq_exists_tendsto
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    {Q : Set E} (hQ : IsCompact Q)
    {f : ℕ → LocLp E p T} (hf : IsCompact (closure (range f)))
    {φ : ℕ → C(T, E)} (hφQ : ∀ (n : ℕ) (t : T), φ n t ∈ Q)
    (hsol : ∀ n : ℕ, IsMildSolution S (f n) (φ n))
    (ψ : ℕ → ℕ) :
    ∃ (θ : ℕ → ℕ) (uLim : C(T, E)), StrictMono θ ∧
      Tendsto (fun n ↦ φ (ψ (θ n))) atTop (𝓝 uLim) := by
  have hab : ∀ N : ℕ, ∃ q : T × T, q.1 ≤ q.2 ∧ TimeAxis.box T ((N : ℝ) + 1) ⊆ Icc q.1 q.2 := by
    intro N
    obtain ⟨a, b, hab, hsub⟩ := TimeAxis.box_subset_Icc (T := T) ((N : ℝ) + 1) (by positivity)
    exact ⟨(a, b), hab, hsub⟩
  choose ab hab_le hab_sub using hab
  let Kset : ℕ → Set (LocLp E p T ⊕ E)
    | 0 => Sum.inl '' closure (range f)
    | _ + 1 => Sum.inr '' Q
  have hK_cpt : ∀ k, IsCompact (Kset k)
    | 0 => hf.image continuous_inl
    | _ + 1 => hQ.image continuous_inr
  let seq : ℕ → ℕ → LocLp E p T ⊕ E
    | 0, n => Sum.inl (f (ψ n))
    | N + 1, n => Sum.inr (φ (ψ n) (ab N).1)
  have hseq_mem : ∀ k n, seq k n ∈ Kset k
    | 0, n => ⟨f (ψ n), subset_closure ⟨ψ n, rfl⟩, rfl⟩
    | N + 1, n => ⟨φ (ψ n) (ab N).1, hφQ (ψ n) (ab N).1, rfl⟩
  obtain ⟨θ, hθ_mono, hθ_conv⟩ := exists_subseq_forall_tendsto hK_cpt seq hseq_mem
  have hfLim_ex : ∃ fLim : LocLp E p T, Tendsto (fun n ↦ f (ψ (θ n))) atTop (𝓝 fLim) := by
    obtain ⟨z, ⟨fLim, _, rfl⟩, hz⟩ := hθ_conv 0
    have hfst : Continuous (Sum.elim id (fun _ : E ↦ fLim) : LocLp E p T ⊕ E → LocLp E p T) :=
      Continuous.sumElim continuous_id continuous_const
    exact ⟨fLim, by simpa [seq, Function.comp_def] using hfst.continuousAt.tendsto.comp hz⟩
  obtain ⟨fLim, hfLim'⟩ := hfLim_ex
  have ha_conv : ∀ N : ℕ, ∃ z ∈ Q, Tendsto (fun n ↦ φ (ψ (θ n)) (ab N).1) atTop (𝓝 z) := by
    intro N
    obtain ⟨w, ⟨z, hzQ, rfl⟩, hw⟩ := hθ_conv (N + 1)
    have hsnd : Continuous (Sum.elim (fun _ : LocLp E p T ↦ z) id : LocLp E p T ⊕ E → E) :=
      Continuous.sumElim continuous_const continuous_id
    exact ⟨z, hzQ, by simpa [seq, Function.comp_def] using hsnd.continuousAt.tendsto.comp hw⟩
  have hcau_box : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K,
      ∀ t ∈ TimeAxis.box T ((N : ℝ) + 1), ‖φ (ψ (θ m)) t - φ (ψ (θ n)) t‖ < ε := by
    intro N ε hε
    obtain ⟨ℓN, hℓN, hab_box⟩ :=
      exists_box_superset_of_isCompact (T := T) (isCompact_Icc_timeAxis (ab N).1 (ab N).2)
    obtain ⟨M, hMpos, hM⟩ :=
      exists_const_norm_sub_le_on_Icc (p := p) S (ab N).1 (ab N).2 (hab_le N)
    obtain ⟨zN, _, hzN⟩ := ha_conv N
    have hca_pt : CauchySeq (fun n ↦ φ (ψ (θ n)) (ab N).1) := hzN.cauchySeq
    have hca_f : ∀ δ : ℝ, 0 < δ → ∃ K₀ : ℕ, ∀ m ≥ K₀, ∀ n ≥ K₀,
        LocLp.seminorm ℓN hℓN (f (ψ (θ m)) - f (ψ (θ n))) < δ := by
      have hsem := (LocLp.tendsto_iff_forall_seminorm_tendsto.mp hfLim') ℓN hℓN
      intro δ hδ
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hsem (δ / 2) (half_pos hδ)
      refine ⟨K₀, fun m hm n hn ↦ ?_⟩
      have hm' : LocLp.seminorm ℓN hℓN (f (ψ (θ m)) - fLim) < δ / 2 := by
        have h := hK₀ m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminorm_nonneg _ _ _)] at h
      have hn' : LocLp.seminorm ℓN hℓN (f (ψ (θ n)) - fLim) < δ / 2 := by
        have h := hK₀ n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminorm_nonneg _ _ _)] at h
      have htri : f (ψ (θ m)) - f (ψ (θ n)) =
          (f (ψ (θ m)) - fLim) - (f (ψ (θ n)) - fLim) := by abel
      rw [htri]
      exact (LocLp.seminorm_sub_le _ _ _ _).trans_lt (by linarith)
    rw [Metric.cauchySeq_iff] at hca_pt
    obtain ⟨K₁, hK₁⟩ := hca_pt (ε / (2 * M)) (by positivity)
    obtain ⟨K₂, hK₂⟩ := hca_f (ε / (2 * M)) (by positivity)
    refine ⟨max K₁ K₂, fun m hm n hn t ht ↦ ?_⟩
    have h1 : ‖φ (ψ (θ m)) (ab N).1 - φ (ψ (θ n)) (ab N).1‖ < ε / (2 * M) := by
      rw [← dist_eq_norm]
      exact hK₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h2 : LocLp.seminorm ℓN hℓN (f (ψ (θ m)) - f (ψ (θ n))) < ε / (2 * M) :=
      hK₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    have htot := hM (hsol (ψ (θ m))) (hsol (ψ (θ n))) hℓN hab_box t (hab_sub N ht)
    calc ‖φ (ψ (θ m)) t - φ (ψ (θ n)) t‖
        ≤ M * (‖φ (ψ (θ m)) (ab N).1 - φ (ψ (θ n)) (ab N).1‖ +
            LocLp.seminorm ℓN hℓN (f (ψ (θ m)) - f (ψ (θ n)))) := htot
      _ < M * (ε / (2 * M) + ε / (2 * M)) :=
          mul_lt_mul_of_pos_left (add_lt_add h1 h2) hMpos
      _ = ε := by field_simp [hMpos.ne']; ring
  obtain ⟨uLim, huLim⟩ := exists_tendsto_of_uniformCauchy_box hcau_box
  exact ⟨θ, uLim, hθ_mono, huLim⟩

/-- **Lemma `lISP1`(i)**: if $Q \subseteq E$ is compact, $\{\varphi_n\} \subset C(T, E)$ takes
values in $Q$, $\{f_n\}$ is precompact in $L^p_{\mathrm{loc}}(T, E)$, and each $\varphi_n$ is a
mild solution of $x' = A x + f_n(t)$, then $\{\varphi_n\}$ is precompact in $C(T, E)$. -/
theorem mildSolution_seq_precompact
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    {Q : Set E} (hQ : IsCompact Q)
    {f : ℕ → LocLp E p T} (hf : IsCompact (closure (range f)))
    {φ : ℕ → C(T, E)} (hφQ : ∀ (n : ℕ) (t : T), φ n t ∈ Q)
    (hsol : ∀ n : ℕ, IsMildSolution S (f n) (φ n)) :
    IsCompact (closure (range φ)) :=
  isCompact_closure_range_of_subseq_tendsto hQ hφQ
    (mildSolution_subseq_exists_tendsto S hQ hf hφQ hsol)

/-- **Lemma `lISP1`(ii)(b)**: if $f_n \to f$ in $L^p_{\mathrm{loc}}(T, E)$ and $\varphi_{n_k} \to
\widetilde{\varphi}$ in $C(T, E)$ along a subsequence where each $\varphi_n$ is a mild solution
with forcing $f_n$, then $\widetilde{\varphi}$ is a mild solution with forcing $f$. -/
theorem mildSolution_limit_isMildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    {f : ℕ → LocLp E p T} {fLim : LocLp E p T} (hf : Tendsto f atTop (𝓝 fLim))
    {φ : ℕ → C(T, E)} (hsol : ∀ n : ℕ, IsMildSolution S (f n) (φ n))
    {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop)
    {φLim : C(T, E)} (hφLim : Tendsto (fun k ↦ φ (θ k)) atTop (𝓝 φLim)) :
    IsMildSolution S fLim φLim := by
  intro t₀ t ht₀
  obtain ⟨ℓ, hℓ, hsub⟩ :=
    exists_box_superset_of_isCompact (T := T) (isCompact_Icc_timeAxis t₀ t)
  obtain ⟨M, hMpos, hM⟩ := exists_const_norm_mildFormula_sub_le (p := p) S t₀ t ht₀
  have ht₀_lim : Tendsto (fun k ↦ φ (θ k) t₀) atTop (𝓝 (φLim t₀)) :=
    (continuous_eval_const t₀).continuousAt.tendsto.comp hφLim
  have ht_lim : Tendsto (fun k ↦ φ (θ k) t) atTop (𝓝 (φLim t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hφLim
  have hf_sub : Tendsto (fun k ↦ f (θ k)) atTop (𝓝 fLim) := hf.comp hθ
  have hsem := (LocLp.tendsto_iff_forall_seminorm_tendsto.mp hf_sub) ℓ hℓ
  let rhs : E := S.realOperator (TimeAxis.toReal t - TimeAxis.toReal t₀) (φLim t₀) +
    ∫ s in Icc t₀ t,
      S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) ((fLim.1 : T → E) s)
      ∂(TimeAxis.measure T)
  have hrhs_lim : Tendsto (fun k ↦ φ (θ k) t) atTop (𝓝 rhs) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ht₀_lim (ε / (2 * M)) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hsem (ε / (2 * M)) (by positivity)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : ‖φ (θ k) t₀ - φLim t₀‖ < ε / (2 * M) := by
      rw [← dist_eq_norm]
      exact hK₁ k ((le_max_left _ _).trans hk)
    have h2 : LocLp.seminorm ℓ hℓ (f (θ k) - fLim) < ε / (2 * M) := by
      have h := hK₂ k ((le_max_right _ _).trans hk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminorm_nonneg _ _ _)] at h
    rw [dist_eq_norm, hsol (θ k) t₀ t ht₀]
    have htot := hM (φ (θ k) t₀) (φLim t₀) (f (θ k)) fLim hℓ hsub t ⟨ht₀, le_rfl⟩
    calc ‖(S.realOperator (TimeAxis.toReal t - TimeAxis.toReal t₀) (φ (θ k) t₀) +
            ∫ s in Icc t₀ t,
              S.realOperator (TimeAxis.toReal t - TimeAxis.toReal s) (((f (θ k)).1 : T → E) s)
              ∂(TimeAxis.measure T)) - rhs‖
        ≤ M * (‖φ (θ k) t₀ - φLim t₀‖ + LocLp.seminorm ℓ hℓ (f (θ k) - fLim)) := htot
      _ < M * (ε / (2 * M) + ε / (2 * M)) :=
          mul_lt_mul_of_pos_left (add_lt_add h1 h2) hMpos
      _ = ε := by field_simp [hMpos.ne']; ring
  exact tendsto_nhds_unique ht_lim hrhs_lim

/-- **Lemma `lISP1`(iii) (one-sided / forward case)**: if $\{\varphi_n\} \subset C(T, E)$ are
mild solutions for $f_n \to f$ in $L^p_{\mathrm{loc}}(T, E)$, $t_0 \in T$ satisfies $t_0 \le t$
for all $t \in T$ (such as $T = \mathbb{R}_{\ge 0}, t_0 = 0$), $\varphi_n(t_0) \to x_0$, and
$\varphi$ is a mild solution for $f$ with $\varphi(t_0) = x_0$, then $\varphi_n \to \varphi$ in
$C(T, E)$. -/
theorem mildSolution_seq_tendsto_of_forall_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    {f : ℕ → LocLp E p T} {fLim : LocLp E p T} (hf : Tendsto f atTop (𝓝 fLim))
    {φ : ℕ → C(T, E)} (hsol : ∀ n : ℕ, IsMildSolution S (f n) (φ n))
    {t₀ : T} (ht₀_min : ∀ t : T, t₀ ≤ t)
    {x₀ : E} (hx₀ : Tendsto (fun n ↦ φ n t₀) atTop (𝓝 x₀))
    {φLim : C(T, E)} (hφLim_sol : IsMildSolution S fLim φLim) (hφLim₀ : φLim t₀ = x₀) :
    Tendsto φ atTop (𝓝 φLim) := by
  rw [tendsto_continuousMap_iff_forall_box]
  intro ℓ hℓ
  obtain ⟨a, b, hab, hsub⟩ := TimeAxis.box_subset_Icc (T := T) ℓ hℓ.le
  have ht₀b : t₀ ≤ b := ht₀_min b
  obtain ⟨ℓ', hℓ', hsub'⟩ :=
    exists_box_superset_of_isCompact (T := T) (isCompact_Icc_timeAxis t₀ b)
  obtain ⟨M, hMpos, hM⟩ := exists_const_norm_sub_le_on_Icc (p := p) S t₀ b ht₀b
  have hsem := (LocLp.tendsto_iff_forall_seminorm_tendsto.mp hf) ℓ' hℓ'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hx₀ (ε / (2 * M)) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hsem (ε / (2 * M)) (by positivity)
  refine eventually_atTop.mpr ⟨max K₁ K₂, fun n hn t ht ↦ ?_⟩
  have h1 : ‖φLim t₀ - φ n t₀‖ < ε / (2 * M) := by
    rw [hφLim₀, ← dist_eq_norm, dist_comm]
    exact hK₁ n ((le_max_left _ _).trans hn)
  have h2 : LocLp.seminorm ℓ' hℓ' (fLim - f n) < ε / (2 * M) := by
    have h := hK₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminorm_nonneg _ _ _)] at h
    have hneg : fLim - f n = -(f n - fLim) := by abel
    rwa [hneg, LocLp.seminorm_neg]
  rw [dist_eq_norm]
  calc ‖φLim t - φ n t‖
      ≤ M * (‖φLim t₀ - φ n t₀‖ + LocLp.seminorm ℓ' hℓ' (fLim - f n)) :=
        hM hφLim_sol (hsol n) hℓ' hsub' t ⟨ht₀_min t, (hsub ht).2⟩
    _ < M * (ε / (2 * M) + ε / (2 * M)) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hMpos
    _ = ε := by field_simp [hMpos.ne']; ring

private def monoSubIndex (ψ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (monoSubIndex ψ k + 1) (ψ (monoSubIndex ψ k) + 1)

private lemma strictMono_comp_monoSubIndex {ψ : ℕ → ℕ} (hψ_ge : ∀ k : ℕ, k ≤ ψ k) :
    StrictMono (fun k ↦ ψ (monoSubIndex ψ k)) := by
  intro a b hab
  induction hab with
  | refl =>
    have h1 : ψ (monoSubIndex ψ a) < monoSubIndex ψ (a + 1) := by
      simp only [monoSubIndex]
      exact lt_of_lt_of_le (Nat.lt_succ_self (ψ (monoSubIndex ψ a)))
        (le_max_right (monoSubIndex ψ a + 1) _)
    exact h1.trans_le (hψ_ge _)
  | @step m hm ih =>
    have h1 : ψ (monoSubIndex ψ m) < monoSubIndex ψ (m + 1) := by
      simp only [monoSubIndex]
      exact lt_of_lt_of_le (Nat.lt_succ_self (ψ (monoSubIndex ψ m)))
        (le_max_right (monoSubIndex ψ m + 1) _)
    exact ih.trans (h1.trans_le (hψ_ge _))

/-- **Lemma `lISP1`(iii) (two-sided injective-semigroup case)**:
if $Q \subseteq E$ is compact, $\{\varphi_n\} \subset C(T, Q)$ are mild solutions for $f_n \to f$
in $L^p_{\mathrm{loc}}(T, E)$, $S(r)$ is injective for every $r > 0$ (in particular for
$S = \mathrm{id}$), $\varphi_n(t_0) \to x_0$, and $\varphi$ is a mild solution for $f$ with
$\varphi(t_0) = x_0$, then $\varphi_n \to \varphi$ in $C(T, E)$. -/
theorem mildSolution_seq_tendsto_of_injective
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (hinj : ∀ r : ℝ, 0 < r → Function.Injective (S.realOperator r))
    {Q : Set E} (hQ : IsCompact Q)
    {f : ℕ → LocLp E p T} {fLim : LocLp E p T} (hf : Tendsto f atTop (𝓝 fLim))
    {φ : ℕ → C(T, E)} (hφQ : ∀ (n : ℕ) (t : T), φ n t ∈ Q)
    (hsol : ∀ n : ℕ, IsMildSolution S (f n) (φ n))
    {t₀ : T} {x₀ : E} (hx₀ : Tendsto (fun n ↦ φ n t₀) atTop (𝓝 x₀))
    {φLim : C(T, E)} (hφLim_sol : IsMildSolution S fLim φLim) (hφLim₀ : φLim t₀ = x₀) :
    Tendsto φ atTop (𝓝 φLim) := by
  have hf_cpt : IsCompact (closure (range f)) :=
    hf.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hf.isCompact_insert_range.isClosed)
  suffices hsub_conv : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun k ↦ φ (ψ (θ k))) atTop (𝓝 φLim) by
    rw [(nhds_basis_opens φLim).tendsto_right_iff]
    rintro U ⟨hφLimU, hUopen⟩
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ k : ℕ, ∃ n ≥ k, φ n ∉ U := by
      intro k
      obtain ⟨n, hnU, hnk⟩ := (hnot.and_eventually (eventually_ge_atTop k)).exists
      exact ⟨n, hnk, hnU⟩
    choose ψ hψ_ge hψ_notU using hex
    obtain ⟨θ, hθ_mono, hθ_lim⟩ :=
      hsub_conv (fun k ↦ ψ (monoSubIndex ψ k)) (strictMono_comp_monoSubIndex hψ_ge)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hθ_lim.eventually (hUopen.mem_nhds hφLimU))
    exact hψ_notU (monoSubIndex ψ (θ K)) (hK K le_rfl)
  intro ψ hψ_mono
  obtain ⟨θ, gLim, hθ_mono, hgLim⟩ := mildSolution_subseq_exists_tendsto S hQ hf_cpt hφQ hsol ψ
  have hgLim_sol : IsMildSolution S fLim gLim :=
    mildSolution_limit_isMildSolution S hf hsol
      (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop) hgLim
  have hgLim₀ : gLim t₀ = x₀ := by
    have h1 : Tendsto (fun k ↦ φ (ψ (θ k)) t₀) atTop (𝓝 (gLim t₀)) :=
      (continuous_eval_const t₀).continuousAt.tendsto.comp hgLim
    have h2 : Tendsto (fun k ↦ φ (ψ (θ k)) t₀) atTop (𝓝 x₀) :=
      hx₀.comp (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have heq : gLim = φLim := by
    ext t
    rcases le_total t₀ t with ht | ht
    · rw [hgLim_sol t₀ t ht, hφLim_sol t₀ t ht, hgLim₀, hφLim₀]
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hgLim₀.trans hφLim₀.symm
      · have hr_pos : 0 < TimeAxis.toReal t₀ - TimeAxis.toReal t := by
          have := TimeAxis.toReal_lt_toReal.mpr hlt; linarith
        refine hinj (TimeAxis.toReal t₀ - TimeAxis.toReal t) hr_pos ?_
        have hg := hgLim_sol t t₀ ht
        have hφ := hφLim_sol t t₀ ht
        rw [hgLim₀] at hg
        rw [hφLim₀] at hφ
        exact add_right_cancel (hg.symm.trans hφ)
  subst heq
  exact ⟨θ, hθ_mono, hgLim⟩

/-- **Corollary `corISP1` (two-sided Lagrange stability)**: if $f \in L^p_{\mathrm{loc}}(T, E)$ is
Lagrange stable (`IsCompact (closure (LocLp.shiftFlow.orbit f))`), then every compact mild
solution $u \in C(T, E)$ (`IsCompact (closure (range u))`) is Lagrange stable in
`continuousMapShiftFlow`. -/
theorem IsMildSolution.isLagrangeStable
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {f : LocLp E p T} {u : C(T, E)} (hu : IsMildSolution S f u)
    (hf : IsCompact (closure (LocLp.shiftFlow.orbit f)))
    (hu_cpt : IsCompact (closure (range u))) :
    IsCompact (closure (continuousMapShiftFlow.orbit u)) := by
  refine isCompact_closure_range_of_subseq_tendsto hu_cpt
    (fun h t ↦ subset_closure ⟨t + h, rfl⟩) (fun hseq ↦ ?_)
  have hf_seq_cpt : IsCompact (closure (range (fun n ↦ LocLp.translate (hseq n) f))) := by
    refine hf.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨hseq n, rfl⟩
  exact mildSolution_subseq_exists_tendsto S hu_cpt hf_seq_cpt
    (fun n t ↦ subset_closure ⟨t + hseq n, rfl⟩)
    (fun n ↦ hu.translate (hseq n)) id

/-- **Corollary `corISP1` (positive Lagrange stability)**: if $f \in L^p_{\mathrm{loc}}(T, E)$ is
positively Lagrange stable (`LocLp.shiftFlow.IsPosLagrangeStable f`), then every compact mild
solution $u \in C(T, E)$ is positively Lagrange stable in `continuousMapShiftFlow`. -/
theorem IsMildSolution.isPosLagrangeStable
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {f : LocLp E p T} {u : C(T, E)} (hu : IsMildSolution S f u)
    (hf : LocLp.shiftFlow.IsPosLagrangeStable f)
    (hu_cpt : IsCompact (closure (range u))) :
    IsCompact (closure (continuousMapShiftFlow.forwardOrbit u)) := by
  refine isCompact_closure_range_of_subseq_tendsto hu_cpt
    (fun h t ↦ subset_closure ⟨t + h.1, rfl⟩) (fun hseq ↦ ?_)
  have hf_seq_cpt : IsCompact (closure (range (fun n ↦ LocLp.translate (hseq n).1 f))) := by
    refine hf.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨hseq n, rfl⟩
  exact mildSolution_subseq_exists_tendsto S hu_cpt hf_seq_cpt
    (fun n t ↦ subset_closure ⟨t + (hseq n).1, rfl⟩)
    (fun n ↦ hu.translate (hseq n).1) id

/-- **Corollary `corISP2` (two-sided Lagrange stability of compact primitives)**: if $f$ is
Lagrange stable in `LocLp.shiftFlow`, then every compact primitive $F \in C(T, E)$ of $f$ is
Lagrange stable in `continuousMapShiftFlow`. -/
theorem isLagrangeStable_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hf : IsCompact (closure (LocLp.shiftFlow.orbit f)))
    (hFcpt : IsCompact (closure (range F))) :
    IsCompact (closure (continuousMapShiftFlow.orbit F)) :=
  ((isMildSolution_id_iff_primitive f F).mpr hprim).isLagrangeStable hf hFcpt

/-- **Corollary `corISP2` (positive Lagrange stability of compact primitives)**: if $f$ is
positively Lagrange stable in `LocLp.shiftFlow`, then every compact primitive $F \in C(T, E)$ of
$f$ is positively Lagrange stable in `continuousMapShiftFlow`. -/
theorem isPosLagrangeStable_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hf : LocLp.shiftFlow.IsPosLagrangeStable f)
    (hFcpt : IsCompact (closure (range F))) :
    IsCompact (closure (continuousMapShiftFlow.forwardOrbit F)) :=
  ((isMildSolution_id_iff_primitive f F).mpr hprim).isPosLagrangeStable hf hFcpt

local instance instFactOneLeOneMild : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-- **Source erratum counterexample for Lemma `lISP1`(iii) on $T = \mathbb{R}$**: when
$T = \mathbb{R}$ and the $C_0$-semigroup $S$ on $C([0, 1], \mathbb{R})$ is not injective, two
distinct mild solutions $\varphi_{\mathrm{Lim}}$ and $0$ of $x' = A x + 0$ agree at $t_0 = 0$
($\varphi_{\mathrm{Lim}}(0) = 0$) while differing for $t < 0$, so $\varphi_n = 0$ does not converge
to $\varphi_{\mathrm{Lim}}$ in $C(\mathbb{R}, C([0, 1], \mathbb{R}))$. -/
theorem not_mildSolution_seq_tendsto_on_real_of_noninjective :
    ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup (C(Icc (0 : ℝ) 1, ℝ)))
      (Q : Set (C(Icc (0 : ℝ) 1, ℝ))) (_ : IsCompact Q)
      (f : ℕ → LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ) (fLim : LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ)
      (φ : ℕ → C(ℝ, C(Icc (0 : ℝ) 1, ℝ))) (φLim : C(ℝ, C(Icc (0 : ℝ) 1, ℝ))),
      Tendsto f atTop (𝓝 fLim) ∧
      (∀ (n : ℕ) (t : ℝ), φ n t ∈ Q) ∧
      (∀ n : ℕ, IsMildSolution S (f n) (φ n)) ∧
      Tendsto (fun n ↦ φ n 0) atTop (𝓝 (0 : C(Icc (0 : ℝ) 1, ℝ))) ∧
      IsMildSolution S fLim φLim ∧
      φLim 0 = 0 ∧
      ¬ Tendsto φ atTop (𝓝 φLim) := by
  have hmem : ∀ (t : ℝ≥0) (x : Icc (0 : ℝ) 1), 1 - (1 - x.1) * Real.exp (-t.1) ∈ Icc (0 : ℝ) 1 := by
    intro t x
    have hx0 : 0 ≤ 1 - x.1 := sub_nonneg.mpr x.2.2
    have hx1 : 1 - x.1 ≤ 1 := by linarith [x.2.1]
    have he0 : 0 ≤ Real.exp (-t.1) := Real.exp_nonneg _
    have he1 : Real.exp (-t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.2])
    constructor <;> nlinarith
  let stepMap : ℝ≥0 → C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun t g ↦
    ⟨fun x ↦ g ⟨1 - (1 - x.1) * Real.exp (-t.1), hmem t x⟩,
    g.continuous.comp (Continuous.subtype_mk
      (continuous_const.sub ((continuous_const.sub continuous_subtype_val).mul
        continuous_const)) (hmem t))⟩
  let op : ℝ≥0 → C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := fun t ↦
    { toFun := stepMap t
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          ({ toFun := stepMap t
             map_add' := fun _ _ ↦ by ext; rfl
             map_smul' := fun _ _ ↦ by ext; rfl } :
             C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ)) 1 fun g ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, ContinuousMap.norm_le (stepMap t g) (norm_nonneg g)]
        intro x
        exact g.norm_coe_le_norm _ }
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup (C(Icc (0 : ℝ) 1, ℝ)) :=
    { toFun := op
      map_zero' := by
        ext g x
        simp only [op, stepMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.coe_mk, ContinuousLinearMap.id_apply]
        congr 1
        ext
        change 1 - (1 - x.1) * Real.exp (-(0 : ℝ≥0).1) = x.1
        simp
      map_add' := fun s t ↦ by
        ext g x
        simp only [op, stepMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply]
        congr 1
        ext
        change 1 - (1 - x.1) * Real.exp (-(s.1 + t.1)) =
          1 - (1 - (1 - (1 - x.1) * Real.exp (-s.1))) * Real.exp (-t.1)
        simp only [sub_sub_cancel]
        rw [neg_add, mul_assoc, ← Real.exp_add]
      continuousAt_zero' := fun g ↦ by
        have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc ε hε
        refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
        rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
        intro x
        refine hδ_unif ?_
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have ht0 : 0 ≤ t.1 := t.2
        have ht_lt : t.1 < δ := by
          have hdist : |t.1| < min δ 1 := by simpa [NNReal.dist_eq] using ht
          exact lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hdist (min_le_left _ _))
        have hx0 : 0 ≤ 1 - x.1 := sub_nonneg.mpr x.2.2
        have hx1 : 1 - x.1 ≤ 1 := by linarith [x.2.1]
        have he1 : Real.exp (-t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hge : 1 - t.1 ≤ Real.exp (-t.1) := by
          have := Real.add_one_le_exp (-t.1)
          linarith
        have hdiff_nonneg : 0 ≤ (1 - x.1) * (1 - Real.exp (-t.1)) :=
          mul_nonneg hx0 (sub_nonneg.mpr he1)
        have hdiff_le : (1 - x.1) * (1 - Real.exp (-t.1)) ≤ t.1 := by nlinarith
        dsimp only
        have hzero_exp : Real.exp (-(0 : ℝ≥0).1) = 1 := by simp
        rw [hzero_exp, mul_one, sub_sub_cancel]
        constructor <;> nlinarith }
  let φLim : C(ℝ, C(Icc (0 : ℝ) 1, ℝ)) :=
    ⟨fun t ↦ ⟨fun x ↦ max 0 ((1 - x.1) * Real.exp (-t) - 1),
      continuous_const.max (((continuous_const.sub continuous_subtype_val).mul
        continuous_const).sub continuous_const)⟩,
      by
        rw [continuous_iff_continuousAt]
        intro t₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hcont_exp : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) t₀ :=
          (Real.continuous_exp.comp continuous_neg).continuousAt
        obtain ⟨δ, hδ, hδ_exp⟩ := Metric.continuousAt_iff.mp hcont_exp ε hε
        refine ⟨δ, hδ, fun t ht ↦ ?_⟩
        rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
        intro x
        dsimp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk]
        rw [max_comm 0 _, max_comm 0 _]
        have h1 : |max ((1 - x.1) * Real.exp (-t) - 1) 0 -
            max ((1 - x.1) * Real.exp (-t₀) - 1) 0| ≤
            |((1 - x.1) * Real.exp (-t) - 1) - ((1 - x.1) * Real.exp (-t₀) - 1)| :=
          abs_max_sub_max_le_abs _ _ _
        have h2 : ((1 - x.1) * Real.exp (-t) - 1) - ((1 - x.1) * Real.exp (-t₀) - 1) =
            (1 - x.1) * (Real.exp (-t) - Real.exp (-t₀)) := by ring
        rw [Real.norm_eq_abs]
        have hx0 : 0 ≤ 1 - x.1 := sub_nonneg.mpr x.2.2
        have hx1 : 1 - x.1 ≤ 1 := by linarith [x.2.1]
        have hexp_lt : |Real.exp (-t) - Real.exp (-t₀)| < ε := by
          simpa [Real.dist_eq] using hδ_exp ht
        calc |max ((1 - x.1) * Real.exp (-t) - 1) 0 - max ((1 - x.1) * Real.exp (-t₀) - 1) 0|
            ≤ |(1 - x.1) * (Real.exp (-t) - Real.exp (-t₀))| := by rwa [h2] at h1
          _ = (1 - x.1) * |Real.exp (-t) - Real.exp (-t₀)| := by
              rw [abs_mul, abs_of_nonneg hx0]
          _ ≤ 1 * |Real.exp (-t) - Real.exp (-t₀)| :=
              mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
          _ < ε := by linarith⟩
  have hzero_int : ∀ a b : ℝ, ∫ s in Icc a b,
      S.realOperator (TimeAxis.toReal b - TimeAxis.toReal s)
        (((0 : LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ).1 : ℝ → C(Icc (0 : ℝ) 1, ℝ)) s)
      ∂(TimeAxis.measure ℝ) = 0 := by
    intro a b
    have hae : (fun s : ℝ ↦ S.realOperator (TimeAxis.toReal b - TimeAxis.toReal s)
        (((0 : LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ).1 : ℝ → C(Icc (0 : ℝ) 1, ℝ)) s)) =ᵐ[
        (TimeAxis.measure ℝ).restrict (Icc a b)] 0 := by
      filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_zero (α := ℝ)
        (β := C(Icc (0 : ℝ) 1, ℝ)) (μ := TimeAxis.measure ℝ))] with s hs
      change S.realOperator _ (((0 : ℝ →ₘ[TimeAxis.measure ℝ] C(Icc (0 : ℝ) 1, ℝ)) s)) = 0
      rw [hs, Pi.zero_apply, map_zero]
    rw [integral_congr_ae hae]
    simp
  refine ⟨S, ({0} : Set (C(Icc (0 : ℝ) 1, ℝ))), isCompact_singleton,
    (fun _ ↦ (0 : LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ)),
    (0 : LocLp (C(Icc (0 : ℝ) 1, ℝ)) 1 ℝ), (fun _ ↦ (0 : C(ℝ, C(Icc (0 : ℝ) 1, ℝ)))), φLim,
    tendsto_const_nhds, fun _ _ ↦ mem_singleton _, ?_, tendsto_const_nhds, ?_, ?_, ?_⟩
  · intro _ a b hab
    rw [hzero_int a b]
    simp
  · intro a b hab
    rw [hzero_int a b, add_zero]
    ext x
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have hnn : (b - a).toNNReal.1 = b - a := Real.coe_toNNReal (b - a) hba0
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    simp only [TimeAxis.toReal, id_eq, S, op, φLim, ContinuousMap.coe_mk]
    congr 1
    dsimp only [Subtype.coe_mk]
    rw [hnn, sub_sub_cancel, mul_assoc, ← Real.exp_add]
    ring_nf
  · ext x
    simp only [φLim, ContinuousMap.coe_mk, neg_zero, Real.exp_zero, mul_one,
      ContinuousMap.zero_apply]
    exact max_eq_left (by linarith [x.2.1])
  · intro hlim
    have hev := (continuous_eval_const (-1 : ℝ)).continuousAt.tendsto.comp hlim
    have h0 : (0 : C(Icc (0 : ℝ) 1, ℝ)) = φLim (-1) := tendsto_nhds_unique tendsto_const_nhds hev
    have hval := congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g ⟨0, le_rfl, zero_le_one⟩) h0
    simp only [φLim, ContinuousMap.zero_apply, ContinuousMap.coe_mk, sub_zero, neg_neg,
      one_mul] at hval
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith [le_max_right (0 : ℝ) (Real.exp 1 - 1)]

end MildSolutionStability

end Papers.arxiv_2603_07503
