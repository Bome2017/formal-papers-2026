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

public import PaperLib.Dynamics.Flow.MinimalSet
public import Papers.arxiv_2603_07503.MildSolutions

/-!
# Recurrence Comparability and Skew-Product Structure of Primitives

This module formalizes Section 3.2 of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`):

1. **$S^p$ Poisson stability (`defPS1`)**:
   - `IsSpPoissonStable`: Poisson stability of $f \in L^p_{\mathrm{loc}}(T, E)$ under the shift flow
     `LocLp.shiftFlow`.
2. **Shcherbakov comparability of weakly precompact and precompact primitives (`thP0`, `corP1`,
   `corP2`)**:
   - `isRecurrenceComparable_primitive_of_weaklyPrecompact` (Theorem `thP0`): every bounded
     primitive $F \in C(T, E)$ of $f$ that is weakly precompact along return sequences
     $u \in \mathfrak{N}_f$ satisfies $\mathfrak{N}_f \subseteq \mathfrak{N}_F$.
   - `isRecurrenceComparable_primitive_of_precompact` (Corollary `corP1`) and preservation of
     stationarity, $\tau$-periodicity, and almost recurrence (`isStationary_primitive`,
     `isPeriodic_primitive`, `isAlmostRecurrent_primitive`, Corollary `corP2`).
3. **Skew-product cocycle and strong comparability for recurrent functions (`eqG2`, `thP1`,
   `corP2.01`, `corP2.1`)**:
   - `cocyclePrimitive` and `skewProductFlow` (equation `eqG2`): the additive cocycle
     $\phi(t, v, \psi) = v + \int_0^t \psi(s)\,ds$ and skew-product flow on
     $E \times H(f)$.
   - `isStronglyRecurrenceComparable_primitive_of_isRecurrentPt` (Theorem `thP1`): if $f$ is
     recurrent in `LocLp.shiftFlow`, then every precompact primitive $F$ of $f$ is strongly
     comparable by the character of recurrence with $f$ ($\mathfrak{M}_f \subseteq \mathfrak{M}_F$).
   - `isAlmostPeriodic_primitive`, `isRecurrent_primitive` (Corollary `corP2.01`), and
     `exists_continuous_cocycleSection_of_isRecurrentPt` (Corollary `corP2.1`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal omegaLimit Topology

namespace Papers.arxiv_2603_07503

section RecurrencePrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

/-- A function $f \in L^p_{\mathrm{loc}}(T, E)$ is *$S^p$ Poisson stable* if its motion in the
shift dynamical system $(L^p_{\mathrm{loc}}(T, E), T, \sigma)$ is Poisson stable
(Section 3.2, Definition `defPS1`). -/
def IsSpPoissonStable (f : LocLp E p T) : Prop :=
  LocLp.shiftFlow.IsPosPoissonStable f

/-- Fundamental shift-difference identity for primitives: if $F(t) = F(0) + \int_0^t f(s)\,ds$ for
all $t \in T$, then for all $w, t \in T$,
$$F(t + w) - F(t) = (F(w) - F(0)) + \int_0^t (f^w(s) - f(s))\,ds.$$ -/
lemma primitive_shift_sub_eq {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t) (w t : T) :
    F (t + w) - F t =
      (F w - F 0) + LocLp.intervalIntegral (LocLp.translate w f - f) 0 t := by
  have hu : IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) f F :=
    (isMildSolution_id_iff_primitive f F).mpr hprim
  have htr : ∀ s : T, continuousMapTranslate w F s =
      continuousMapTranslate w F 0 + LocLp.intervalIntegral (LocLp.translate w f) 0 s :=
    (isMildSolution_id_iff_primitive (LocLp.translate w f) (continuousMapTranslate w F)).mp
      (hu.translate w)
  have h1 : F (t + w) = F w + LocLp.intervalIntegral (LocLp.translate w f) 0 t := by
    simpa [continuousMapTranslate_apply] using htr t
  have h2 : F t = F 0 + LocLp.intervalIntegral f 0 t := hprim t
  rw [h1, h2, LocLp.intervalIntegral_sub]
  abel

omit [CompleteSpace E] in
/-- Continuity of $g \mapsto \int_0^t g(s)\,ds$ on `LocLp E p T` for fixed $t \in T$. -/
lemma tendsto_intervalIntegral_zero_of_tendsto {ι : Type*} {l : Filter ι}
    {g : ι → LocLp E p T} {gLim : LocLp E p T} (hg : Tendsto g l (𝓝 gLim)) (t : T) :
    Tendsto (fun i ↦ LocLp.intervalIntegral (g i) 0 t) l
      (𝓝 (LocLp.intervalIntegral gLim 0 t)) := by
  set L : ℝ := max (|TimeAxis.toReal t|) 1
  have hL : 0 < L := by positivity
  have h0_mem : (0 : T) ∈ TimeAxis.box T L := by
    change |TimeAxis.toReal (0 : T)| ≤ L
    rw [TimeAxis.toReal_zero, abs_zero]
    exact hL.le
  have ht_mem : t ∈ TimeAxis.box T L := by
    change |TimeAxis.toReal t| ≤ L
    exact le_max_left _ _
  have hsem : Tendsto (fun i ↦ LocLp.seminorm L hL (g i - gLim)) l (𝓝 0) :=
    (LocLp.tendsto_iff_forall_seminorm_tendsto.mp hg) L hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun i ↦ (|TimeAxis.toReal t|) ^ (1 - 1 / p) * LocLp.seminorm L hL (g i - gLim))
    (fun i ↦ ?_) ?_
  · rw [← LocLp.intervalIntegral_sub]
    rcases le_total (0 : T) t with ht | ht
    · have hsub : Icc (0 : T) t ⊆ TimeAxis.box T L := by
        intro s hs
        change |TimeAxis.toReal s| ≤ L
        rw [abs_le]
        have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
        have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
        rw [TimeAxis.toReal_zero] at hs1
        have ht_le : TimeAxis.toReal t ≤ L := (le_abs_self _).trans (le_max_left _ _)
        constructor <;> linarith
      have ht0 : 0 ≤ TimeAxis.toReal t := by
        simpa [TimeAxis.toReal_zero] using TimeAxis.toReal_le_toReal.mpr ht
      have h := LocLp.norm_intervalIntegral_le_seminorm (g i - gLim) ht hL hsub
      rwa [TimeAxis.toReal_zero, sub_zero, ← abs_of_nonneg ht0] at h
    · rw [LocLp.intervalIntegral_symm (f := g i - gLim) t 0, norm_neg]
      have hsub : Icc t (0 : T) ⊆ TimeAxis.box T L := by
        intro s hs
        change |TimeAxis.toReal s| ≤ L
        rw [abs_le]
        have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
        have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
        rw [TimeAxis.toReal_zero] at hs2
        have ht_ge : -L ≤ TimeAxis.toReal t := by
          have h1 : -|TimeAxis.toReal t| ≤ -(-TimeAxis.toReal t) :=
            neg_le_neg (neg_le_abs (TimeAxis.toReal t))
          have h2 : |TimeAxis.toReal t| ≤ L := le_max_left _ _
          linarith
        constructor <;> linarith
      have ht0 : TimeAxis.toReal t ≤ 0 := by
        simpa [TimeAxis.toReal_zero] using TimeAxis.toReal_le_toReal.mpr ht
      have h := LocLp.norm_intervalIntegral_le_seminorm (g i - gLim) ht hL hsub
      rwa [TimeAxis.toReal_zero, zero_sub, ← abs_of_nonpos ht0] at h
  · simpa using hsem.const_mul ((|TimeAxis.toReal t|) ^ (1 - 1 / p))

/-- Step 1 of Theorem `thP0`: if $F$ is a bounded primitive of $f$ and $u \in \mathfrak{N}_f$
satisfies $F(u_n) - F(0) \to x_0$ as $n \to \infty$, then $x_0 = 0$. -/
private lemma primitive_returnSeq_limit_eq_zero {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hbdd : ∃ C : ℝ, ∀ t : T, ‖F t‖ ≤ C)
    {u : ℕ → T} (hu : u ∈ LocLp.shiftFlow.returnSeqs f)
    {x₀ : E} (hx₀ : Tendsto (fun n : ℕ ↦ F (u n) - F 0) atTop (𝓝 x₀)) :
    x₀ = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := hbdd
  set C₀ : ℝ := C + ‖F 0‖
  have hF₀_bdd : ∀ t : T, ‖F t - F 0‖ ≤ C₀ := fun t ↦
    (norm_sub_le (F t) (F 0)).trans (add_le_add_left (hC t) _)
  let S : ℕ → Set E := fun k ↦ range (fun t : T ↦ (k : ℝ) • x₀ + (F t - F 0))
  have hstep : ∀ k : ℕ, closure (S (k + 1)) ⊆ closure (S k) := by
    intro k
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨t₀, rfl⟩
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun n : ℕ ↦ (k : ℝ) • x₀ + (F (t₀ + u n) - F 0)) ?_
      (Eventually.of_forall fun n ↦ ⟨t₀ + u n, rfl⟩)
    have hsplit : ∀ n : ℕ,
        (k : ℝ) • x₀ + (F (t₀ + u n) - F 0) =
          (k : ℝ) • x₀ + ((F (u n) - F 0) +
            LocLp.intervalIntegral (LocLp.translate (u n) f - f) 0 t₀ + (F t₀ - F 0)) := by
      intro n
      have hsub := primitive_shift_sub_eq hprim (u n) t₀
      calc (k : ℝ) • x₀ + (F (t₀ + u n) - F 0)
          = (k : ℝ) • x₀ + ((F (t₀ + u n) - F t₀) + (F t₀ - F 0)) := by abel
        _ = (k : ℝ) • x₀ + ((F (u n) - F 0) +
              LocLp.intervalIntegral (LocLp.translate (u n) f - f) 0 t₀ + (F t₀ - F 0)) := by
            rw [hsub]
    have hint_lim : Tendsto (fun n : ℕ ↦
        LocLp.intervalIntegral (LocLp.translate (u n) f - f) 0 t₀) atTop (𝓝 0) := by
      have hsub_lim : Tendsto (fun n : ℕ ↦ LocLp.translate (u n) f - f) atTop (𝓝 0) := by
        have hu' : Tendsto (fun n : ℕ ↦ LocLp.translate (u n) f) atTop (𝓝 f) := hu
        rw [Metric.tendsto_atTop] at hu' ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu' ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hd : dist (LocLp.translate (u n) f - f) 0 = dist (LocLp.translate (u n) f) f := by
          change LocLp.frechetDist (LocLp.translate (u n) f - f) 0 =
            LocLp.frechetDist (LocLp.translate (u n) f) f
          simp [LocLp.frechetDist_def]
        rw [hd]
        exact hN n hn
      have h0 : LocLp.intervalIntegral (0 : LocLp E p T) 0 t₀ = 0 := by
        have hsub0 := LocLp.intervalIntegral_sub (0 : LocLp E p T) 0 0 t₀
        simpa using hsub0
      have h := tendsto_intervalIntegral_zero_of_tendsto hsub_lim t₀
      rwa [h0] at h
    have hlim_sum : Tendsto (fun n : ℕ ↦
        (k : ℝ) • x₀ + ((F (u n) - F 0) +
          LocLp.intervalIntegral (LocLp.translate (u n) f - f) 0 t₀ + (F t₀ - F 0)))
        atTop (𝓝 ((k : ℝ) • x₀ + (x₀ + 0 + (F t₀ - F 0)))) :=
      tendsto_const_nhds.add ((hx₀.add hint_lim).add tendsto_const_nhds)
    have heq_lim : (k : ℝ) • x₀ + (x₀ + 0 + (F t₀ - F 0)) =
        ((k + 1 : ℕ) : ℝ) • x₀ + (F t₀ - F 0) := by
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [heq_lim] at hlim_sum
    exact hlim_sum.congr fun n ↦ (hsplit n).symm
  have hnest : ∀ k : ℕ, closure (S k) ⊆ closure (S 0) := by
    intro k
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hstep k).trans ih
  have hmem_S₀ : ∀ k : ℕ, (k : ℝ) • x₀ ∈ closure (S 0) := by
    intro k
    refine hnest k (subset_closure ⟨0, ?_⟩)
    simp
  have hnorm_S₀ : ∀ y ∈ closure (S 0), ‖y‖ ≤ C₀ := by
    have hcl : IsClosed {y : E | ‖y‖ ≤ C₀} := isClosed_le continuous_norm continuous_const
    refine closure_minimal ?_ hcl
    rintro _ ⟨t, rfl⟩
    simpa [S] using hF₀_bdd t
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hne
  obtain ⟨K, hK⟩ := exists_nat_gt (C₀ / ‖x₀‖)
  have hK_le : (K : ℝ) * ‖x₀‖ ≤ C₀ := by
    have h1 := hnorm_S₀ ((K : ℝ) • x₀) (hmem_S₀ K)
    rw [norm_smul, Real.norm_natCast] at h1
    exact h1
  have hK_gt : C₀ < (K : ℝ) * ‖x₀‖ := (div_lt_iff₀ hx₀_pos).mp hK
  linarith

/-- Uniform box convergence of shifted primitives $F^{w_j} \to G$ whenever $F(w_j) \to G(0)$ and
$f^{w_j} \to g$ in `LocLp E p T` for $G(t) = G(0) + \int_0^t g(s)\,ds$. -/
private lemma tendsto_continuousMapTranslate_primitive {f g : LocLp E p T} {F G : C(T, E)}
    (hF : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hG : ∀ t : T, G t = G 0 + LocLp.intervalIntegral g 0 t)
    {ι : Type*} {l : Filter ι} {w : ι → T}
    (hw₀ : Tendsto (fun i ↦ F (w i)) l (𝓝 (G 0)))
    (hwf : Tendsto (fun i ↦ LocLp.translate (w i) f) l (𝓝 g)) :
    Tendsto (fun i ↦ continuousMapTranslate (w i) F) l (𝓝 G) := by
  rw [tendsto_continuousMap_iff_forall_box]
  intro L hL
  set M : ℝ := max L 1
  have hM : 0 < M := by positivity
  have hw₀' : Tendsto (fun i ↦ ‖F (w i) - G 0‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hw₀
  have hsem : Tendsto (fun i ↦ LocLp.seminorm M hM (LocLp.translate (w i) f - g)) l (𝓝 0) :=
    (LocLp.tendsto_iff_forall_seminorm_tendsto.mp hwf) M hM
  have hbound : ∀ (i : ι) (t : T), t ∈ TimeAxis.box T L →
      dist (continuousMapTranslate (w i) F t) (G t) ≤
        ‖F (w i) - G 0‖ + M ^ (1 - 1 / p) * LocLp.seminorm M hM (LocLp.translate (w i) f - g) := by
    intro i t ht
    have hu : IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) f F :=
      (isMildSolution_id_iff_primitive f F).mpr hF
    have htr : ∀ s : T, continuousMapTranslate (w i) F s =
        continuousMapTranslate (w i) F 0 + LocLp.intervalIntegral (LocLp.translate (w i) f) 0 s :=
      (isMildSolution_id_iff_primitive (LocLp.translate (w i) f)
        (continuousMapTranslate (w i) F)).mp (hu.translate (w i))
    have hdiff : continuousMapTranslate (w i) F t - G t =
        (F (w i) - G 0) + LocLp.intervalIntegral (LocLp.translate (w i) f - g) 0 t := by
      rw [htr t, hG t, continuousMapTranslate_apply, zero_add, LocLp.intervalIntegral_sub]
      abel
    rw [dist_eq_norm, hdiff]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ ‖F (w i) - G 0‖)
    have htM : |TimeAxis.toReal t| ≤ M := (ht : |TimeAxis.toReal t| ≤ L).trans (le_max_left L 1)
    have hexp_nonneg : 0 ≤ 1 - 1 / p := by
      have hp1 : (1 : ℝ) ≤ p := Fact.out
      have : 1 / p ≤ 1 := (div_le_one (zero_lt_one.trans_le hp1)).mpr hp1
      linarith
    rcases le_total (0 : T) t with h0t | ht0
    · have hsub : Icc (0 : T) t ⊆ TimeAxis.box T M := by
        intro s hs
        change |TimeAxis.toReal s| ≤ M
        rw [abs_le]
        have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
        have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
        rw [TimeAxis.toReal_zero] at hs1
        have ht_le : TimeAxis.toReal t ≤ M := (le_abs_self _).trans htM
        constructor <;> linarith
      refine (LocLp.norm_intervalIntegral_le_seminorm _ h0t hM hsub).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (LocLp.seminorm_nonneg _ _ _)
      refine Real.rpow_le_rpow (by linarith [TimeAxis.toReal_le_toReal.mpr h0t]) ?_ hexp_nonneg
      rw [TimeAxis.toReal_zero, sub_zero]
      exact (le_abs_self _).trans htM
    · rw [LocLp.intervalIntegral_symm (f := LocLp.translate (w i) f - g) t 0, norm_neg]
      have hsub : Icc t (0 : T) ⊆ TimeAxis.box T M := by
        intro s hs
        change |TimeAxis.toReal s| ≤ M
        rw [abs_le]
        have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
        have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
        rw [TimeAxis.toReal_zero] at hs2
        have ht_ge : -M ≤ TimeAxis.toReal t := by
          have := neg_le_neg ((neg_le_abs (TimeAxis.toReal t)).trans htM)
          simpa using this
        constructor <;> linarith
      refine (LocLp.norm_intervalIntegral_le_seminorm _ ht0 hM hsub).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (LocLp.seminorm_nonneg _ _ _)
      refine Real.rpow_le_rpow (by linarith [TimeAxis.toReal_le_toReal.mpr ht0]) ?_ hexp_nonneg
      rw [TimeAxis.toReal_zero, zero_sub]
      exact (neg_le_abs _).trans htM
  have hlim_rhs : Tendsto (fun i ↦ ‖F (w i) - G 0‖ +
      M ^ (1 - 1 / p) * LocLp.seminorm M hM (LocLp.translate (w i) f - g)) l (𝓝 0) := by
    simpa using hw₀'.add (hsem.const_mul (M ^ (1 - 1 / p)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim_rhs ε hε] with i hi t ht
  have hrhs_nonneg : 0 ≤ ‖F (w i) - G 0‖ +
      M ^ (1 - 1 / p) * LocLp.seminorm M hM (LocLp.translate (w i) f - g) :=
    add_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hM.le _) (LocLp.seminorm_nonneg _ _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hrhs_nonneg] at hi
  rw [dist_comm]
  exact (hbound i t ht).trans_lt hi

/-- Return-time sequences $\mathfrak{N}_x = \{u : \mathbb{N} \to \tau \mid \varphi(u_n, x) \to x\}$
for a continuous flow $\varphi$ on a topological space $X$. -/
def flowReturnSeqs {τ X : Type*} [AddZeroClass τ] [TopologicalSpace τ] [TopologicalSpace X]
    (ϕ : Flow τ X) (x : X) : Set (ℕ → τ) :=
  {u : ℕ → τ | Tendsto (fun n : ℕ ↦ ϕ (u n) x) atTop (𝓝 x)}

/-- Convergence sequences $\mathfrak{M}_x = \{u : \mathbb{N} \to \tau \mid \exists z,\;
\varphi(u_n, x) \to z\}$ for a continuous flow $\varphi$ on a topological space $X$. -/
def flowConvSeqs {τ X : Type*} [AddZeroClass τ] [TopologicalSpace τ] [TopologicalSpace X]
    (ϕ : Flow τ X) (x : X) : Set (ℕ → τ) :=
  {u : ℕ → τ | ∃ z : X, Tendsto (fun n : ℕ ↦ ϕ (u n) x) atTop (𝓝 z)}

/-- Recurrence comparability $\mathfrak{N}_y \subseteq \mathfrak{N}_x$ for flows on general
topological spaces (such as `C(T, E)` equipped with the compact-open topology). -/
def IsFlowRecurrenceComparable {τ X Y : Type*} [AddZeroClass τ] [TopologicalSpace τ]
    [TopologicalSpace X] [TopologicalSpace Y]
    (ϕ : Flow τ X) (ψ : Flow τ Y) (x : X) (y : Y) : Prop :=
  flowReturnSeqs ψ y ⊆ flowReturnSeqs ϕ x

/-- Strong recurrence comparability $\mathfrak{M}_y \subseteq \mathfrak{M}_x$ for flows on
general topological spaces (such as `C(T, E)` equipped with the compact-open topology). -/
def IsFlowStronglyRecurrenceComparable {τ X Y : Type*} [AddZeroClass τ] [TopologicalSpace τ]
    [TopologicalSpace X] [TopologicalSpace Y]
    (ϕ : Flow τ X) (ψ : Flow τ Y) (x : X) (y : Y) : Prop :=
  flowConvSeqs ψ y ⊆ flowConvSeqs ϕ x

/-- **Theorem `thP0` (Shcherbakov comparability of weakly precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ and $F \in C(T, E)$ is a bounded primitive of $f$ that is
weakly precompact along every return sequence $u \in \mathfrak{N}_f$, then $F$ is comparable by
the character of recurrence with $f$, i.e., $\mathfrak{N}_f \subseteq \mathfrak{N}_F$. -/
theorem isRecurrenceComparable_primitive_of_weaklyPrecompact
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hbdd : ∃ C : ℝ, ∀ t : T, ‖F t‖ ≤ C)
    (hwpc : ∀ u ∈ LocLp.shiftFlow.returnSeqs f,
      IsCompact (closure (range (fun n : ℕ ↦ F (u n))))) :
    IsFlowRecurrenceComparable continuousMapShiftFlow
      (LocLp.shiftFlow (E := E) (p := p) (T := T)) F f := by
  intro u hu
  change Tendsto (fun n : ℕ ↦ continuousMapTranslate (u n) F) atTop (𝓝 F)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hu' : (u ∘ ns) ∈ LocLp.shiftFlow.returnSeqs f := hu.comp hns
  obtain ⟨z₀, _, φ, hφ_mono, hz₀⟩ := (hwpc (u ∘ ns) hu').tendsto_subseq
    (fun k ↦ subset_closure ⟨k, rfl⟩)
  have hu'' : (u ∘ ns ∘ φ) ∈ LocLp.shiftFlow.returnSeqs f := hu'.comp hφ_mono.tendsto_atTop
  have hz₀_sub : Tendsto (fun j : ℕ ↦ F (u (ns (φ j))) - F 0) atTop (𝓝 (z₀ - F 0)) :=
    hz₀.sub tendsto_const_nhds
  have hdiff0 : z₀ - F 0 = 0 :=
    primitive_returnSeq_limit_eq_zero hprim hbdd hu'' hz₀_sub
  have hz₀_eq : z₀ = F 0 := sub_eq_zero.mp hdiff0
  rw [hz₀_eq] at hz₀
  exact ⟨φ, tendsto_continuousMapTranslate_primitive hprim hprim hz₀ hu''⟩

/-- **Corollary `corP1` (comparability of precompact primitives)**: every precompact primitive
$F \in C(T, E)$ of $f \in L^p_{\mathrm{loc}}(T, E)$ is comparable by the character of recurrence
with $f$ ($\mathfrak{N}_f \subseteq \mathfrak{N}_F$). -/
theorem isRecurrenceComparable_primitive_of_precompact
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F))) :
    IsFlowRecurrenceComparable continuousMapShiftFlow
      (LocLp.shiftFlow (E := E) (p := p) (T := T)) F f := by
  obtain ⟨C, hC⟩ := hFcpt.isBounded.exists_norm_le
  refine isRecurrenceComparable_primitive_of_weaklyPrecompact hprim
    ⟨C, fun t ↦ hC (F t) (subset_closure ⟨t, rfl⟩)⟩ fun u _ ↦ ?_
  refine hFcpt.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨u n, rfl⟩

/-- A continuous function $\varphi \in C(T, E)$ is *$\tau$-periodic* ($\tau > 0$) if
$\varphi(t + \tau) = \varphi(t)$ for all $t \in T$. -/
def IsContinuousPeriodic (τ : T) (φ : C(T, E)) : Prop :=
  0 < τ ∧ continuousMapTranslate τ φ = φ

/-- A continuous function $\varphi \in C(T, E)$ is *almost recurrent* in the compact-open
topology if for every $\ell > 0$ and $\varepsilon > 0$ the return-time set
$\{p \in T \mid \forall t \in \mathbb{T}_\ell,\; \|\varphi(t + p) - \varphi(t)\| < \varepsilon\}$
is relatively dense in $T$. -/
def IsContinuousAlmostRecurrent (φ : C(T, E)) : Prop :=
  ∀ (L : ℝ) (_ : 0 < L) (ε : ℝ) (_ : 0 < ε),
    {p : T | ∀ t ∈ TimeAxis.box T L, ‖φ (t + p) - φ t‖ < ε}.IsRelativelyDense

/-- A continuous function $\varphi \in C(T, E)$ is *almost periodic* (Bohr almost periodic) if for
every $\varepsilon > 0$ the set
$\{p \in T \mid \forall t \in T,\; \|\varphi(t + p) - \varphi(t)\| < \varepsilon\}$ is relatively
dense in $T$. -/
def IsContinuousAlmostPeriodic (φ : C(T, E)) : Prop :=
  ∀ ε : ℝ, 0 < ε → {p : T | ∀ t : T, ‖φ (t + p) - φ t‖ < ε}.IsRelativelyDense

/-- A continuous function $\varphi \in C(T, E)$ is *recurrent* if it is almost recurrent and its
orbit closure $\overline{\mathcal{O}_\sigma(\varphi)}$ is compact in $C(T, E)$. -/
def IsContinuousRecurrent (φ : C(T, E)) : Prop :=
  IsContinuousAlmostRecurrent φ ∧ IsCompact (closure (continuousMapShiftFlow.orbit φ))

/-- **Corollary `corP2` (stationarity of precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ stationary, then every precompact primitive
$F \in C(T, E)$ of $f$ is stationary. -/
theorem isStationary_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf : LocLp.shiftFlow.IsStationaryPt f) :
    continuousMapShiftFlow.IsStationaryPt F := by
  have hcomp := isRecurrenceComparable_primitive_of_precompact hprim hFcpt
  intro t
  have hret : (fun _ : ℕ ↦ t) ∈ flowReturnSeqs LocLp.shiftFlow f := by
    dsimp [flowReturnSeqs]
    exact tendsto_const_nhds.congr fun _ ↦ (hf t).symm
  exact tendsto_const_nhds_iff.mp (hcomp hret)

/-- **Corollary `corP2` ($\tau$-periodicity of precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ $\tau$-periodic, then every precompact primitive
$F \in C(T, E)$ of $f$ is $\tau$-periodic. -/
theorem isPeriodic_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    {τ : T} (hf : LocLp.shiftFlow.IsPeriodicPt τ f) :
    IsContinuousPeriodic τ F := by
  have hcomp := isRecurrenceComparable_primitive_of_precompact hprim hFcpt
  refine ⟨hf.1, ?_⟩
  have hret : (fun _ : ℕ ↦ τ) ∈ flowReturnSeqs LocLp.shiftFlow f := by
    dsimp [flowReturnSeqs]
    exact tendsto_const_nhds.congr fun _ ↦ (hf.2).symm
  exact tendsto_const_nhds_iff.mp (hcomp hret)

/-- **Corollary `corP2` (almost recurrence of precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ almost recurrent, then every precompact primitive
$F \in C(T, E)$ of $f$ is almost recurrent. -/
theorem isAlmostRecurrent_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf : LocLp.shiftFlow.IsAlmostRecurrentPt f) :
    IsContinuousAlmostRecurrent F := by
  have hcomp := isRecurrenceComparable_primitive_of_precompact hprim hFcpt
  intro L hL ε hε
  suffices hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ p : T, dist (LocLp.shiftFlow p f) f < δ →
        ∀ t ∈ TimeAxis.box T L, ‖F (t + p) - F t‖ < ε by
    obtain ⟨δ, hδpos, hδsub⟩ := hδ
    exact (hf δ hδpos).mono fun p hp ↦ hδsub p hp
  by_contra hno
  push Not at hno
  choose u hu_y hu_x using fun n : ℕ ↦ hno (1 / (n + 1 : ℝ)) (by positivity)
  have hu_ret : u ∈ flowReturnSeqs LocLp.shiftFlow f := by
    rw [flowReturnSeqs, mem_ofPred_eq, Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun n hn ↦ (hu_y n).trans ?_⟩
    have h1 : 1 / r < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at h1
    linarith
  have hx_lim := (tendsto_continuousMap_iff_forall_box.mp (hcomp hu_ret)) L hL
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hx_lim ε hε)
  obtain ⟨tN, htN_box, htN_ge⟩ := hu_x N
  have hlt := hN N le_rfl tN htN_box
  rw [dist_comm, dist_eq_norm] at hlt
  exact not_lt_of_ge htN_ge hlt

/-! ### Skew-product cocycle and strong comparability for recurrent functions (`eqG2`, `thP1`) -/

/-- Additive primitive cocycle $\phi(t, v, g) := v + \int_0^t g(s)\,ds$ over the shift dynamical
system on $L^p_{\mathrm{loc}}(T, E)$ (Section 3.2, equation `eqG2`). -/
noncomputable def cocyclePrimitive (t : T) (v : E) (g : LocLp E p T) : E :=
  v + LocLp.intervalIntegral g 0 t

omit [CompleteSpace E] [Fact (1 ≤ p)] in
@[simp]
lemma cocyclePrimitive_zero (v : E) (g : LocLp E p T) :
    cocyclePrimitive (0 : T) v g = v := by
  simp [cocyclePrimitive]

/-- Cocycle identity $\phi(t + \tau, v, g) = \phi(t, \phi(\tau, v, g), g^\tau)$ for all
$t, \tau \in T$. -/
lemma cocyclePrimitive_add (t τ : T) (v : E) (g : LocLp E p T) :
    cocyclePrimitive (t + τ) v g =
      cocyclePrimitive t (cocyclePrimitive τ v g) (LocLp.translate τ g) := by
  let G : C(T, E) := ⟨fun s ↦ v + LocLp.intervalIntegral g 0 s, LocLp.continuous_primitive g v⟩
  have hprim : ∀ s : T, G s = G 0 + LocLp.intervalIntegral g 0 s := fun s ↦ by
    simp [G]
  have hu : IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) g G :=
    (isMildSolution_id_iff_primitive g G).mpr hprim
  have htr : ∀ s : T, continuousMapTranslate τ G s =
      continuousMapTranslate τ G 0 + LocLp.intervalIntegral (LocLp.translate τ g) 0 s :=
    (isMildSolution_id_iff_primitive (LocLp.translate τ g) (continuousMapTranslate τ G)).mp
      (hu.translate τ)
  have h := htr t
  simpa [G, cocyclePrimitive, continuousMapTranslate_apply] using h

omit [CompleteSpace E] in
/-- Joint continuity of the primitive cocycle $(t, v, g) \mapsto \phi(t, v, g)$ on
$T \times E \times L^p_{\mathrm{loc}}(T, E)$. -/
theorem continuous_cocyclePrimitive :
    Continuous (fun q : T × E × LocLp E p T ↦ cocyclePrimitive q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set L : ℝ := |TimeAxis.toReal q₀.1| + 2
  have hL : 0 < L := by positivity
  have hexp_nonneg : 0 ≤ 1 - 1 / p := by
    have hp1 : (1 : ℝ) ≤ p := Fact.out
    have : 1 / p ≤ 1 := (div_le_one (zero_lt_one.trans_le hp1)).mpr hp1
    linarith
  set C : ℝ := L ^ (1 - 1 / p) + 1
  have hC : 0 < C := by positivity
  set N : ℕ := ⌈L⌉₊
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hNL : L ≤ (N + 1 : ℝ) := (Nat.le_ceil L).trans (by linarith)
  set δ : ℝ := min (ε / 3) (min ((ε / 3) / C) (1 / (N + 1 : ℝ)))
  have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht_nhds : ∀ᶠ t : T in 𝓝 q₀.1,
      |TimeAxis.toReal t - TimeAxis.toReal q₀.1| ≤ 1 ∧
      dist (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 t)
        (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1) < ε / 3 := by
    have h1 : ∀ᶠ t : T in 𝓝 q₀.1, |TimeAxis.toReal t - TimeAxis.toReal q₀.1| ≤ 1 := by
      have hc := Metric.tendsto_nhds.mp
        (TimeAxis.isClosedEmbedding_toReal.continuous.tendsto q₀.1) 1 zero_lt_one
      filter_upwards [hc] with t ht
      simpa [Real.dist_eq] using ht.le
    have h2 := Metric.tendsto_nhds.mp
      ((LocLp.continuous_primitive q₀.2.2 q₀.2.1).tendsto q₀.1) (ε / 3) (by positivity)
    exact h1.and h2
  have hv_nhds : ∀ᶠ v : E in 𝓝 q₀.2.1, dist v q₀.2.1 < δ :=
    Metric.ball_mem_nhds q₀.2.1 hδpos
  have hg_nhds : ∀ᶠ g : LocLp E p T in 𝓝 q₀.2.2, dist g q₀.2.2 < δ :=
    Metric.ball_mem_nhds q₀.2.2 hδpos
  have hprod_nhds : ∀ᶠ q : T × E × LocLp E p T in 𝓝 q₀,
      (|TimeAxis.toReal q.1 - TimeAxis.toReal q₀.1| ≤ 1 ∧
        dist (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q.1)
          (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1) < ε / 3) ∧
      (dist q.2.1 q₀.2.1 < δ ∧ dist q.2.2 q₀.2.2 < δ) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact ht_nhds.prod_mk (hv_nhds.prod_mk hg_nhds)
  filter_upwards [hprod_nhds] with q ⟨⟨hq_t1, hterm3⟩, hq_v, hq_g⟩
  have hdiff : cocyclePrimitive q.1 q.2.1 q.2.2 - cocyclePrimitive q₀.1 q₀.2.1 q₀.2.2 =
      (q.2.1 - q₀.2.1) +
        LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1 +
        ((q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q.1) -
          (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1)) := by
    simp only [cocyclePrimitive, LocLp.intervalIntegral_sub]
    abel
  have hterm1 : ‖q.2.1 - q₀.2.1‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hq_v.trans_le (min_le_left _ _)
  have hrt_le : |TimeAxis.toReal q.1| ≤ L := by
    rw [abs_le] at hq_t1 ⊢
    have h2 := neg_le_abs (TimeAxis.toReal q₀.1)
    have h3 := le_abs_self (TimeAxis.toReal q₀.1)
    constructor <;> linarith
  have hsem_le : LocLp.seminorm L hL (q.2.2 - q₀.2.2) ≤ dist q.2.2 q₀.2.2 := by
    have hmin : min (LocLp.seminorm (N + 1 : ℝ) hNpos (q.2.2 - q₀.2.2))
        (1 / (N + 1 : ℝ)) ≤ dist q.2.2 q₀.2.2 :=
      le_ciSup (LocLp.frechetDist_bddAbove q.2.2 q₀.2.2) N
    have hdist_lt_N : dist q.2.2 q₀.2.2 < 1 / (N + 1 : ℝ) :=
      hq_g.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hnot : ¬ (1 / (N + 1 : ℝ) ≤ LocLp.seminorm (N + 1 : ℝ) hNpos (q.2.2 - q₀.2.2)) := by
      intro hge
      rw [min_eq_right hge] at hmin
      exact not_lt_of_ge hmin hdist_lt_N
    rw [min_eq_left (le_of_not_ge hnot)] at hmin
    exact (LocLp.seminorm_mono hL hNpos hNL _).trans hmin
  have hterm2 : ‖LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1‖ < ε / 3 := by
    have h_int_le : ‖LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1‖ ≤
        L ^ (1 - 1 / p) * LocLp.seminorm L hL (q.2.2 - q₀.2.2) := by
      rcases le_total (0 : T) q.1 with h0t | ht0
      · have hsub : Icc (0 : T) q.1 ⊆ TimeAxis.box T L := by
          intro s hs
          change |TimeAxis.toReal s| ≤ L
          rw [abs_le]
          have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
          have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
          rw [TimeAxis.toReal_zero] at hs1
          have ht_le : TimeAxis.toReal q.1 ≤ L := (le_abs_self _).trans hrt_le
          constructor <;> linarith
        refine (LocLp.norm_intervalIntegral_le_seminorm _ h0t hL hsub).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (LocLp.seminorm_nonneg _ _ _)
        refine Real.rpow_le_rpow (by linarith [TimeAxis.toReal_le_toReal.mpr h0t]) ?_ hexp_nonneg
        rw [TimeAxis.toReal_zero, sub_zero]
        exact (le_abs_self _).trans hrt_le
      · rw [LocLp.intervalIntegral_symm (f := q.2.2 - q₀.2.2) q.1 0, norm_neg]
        have hsub : Icc q.1 (0 : T) ⊆ TimeAxis.box T L := by
          intro s hs
          change |TimeAxis.toReal s| ≤ L
          rw [abs_le]
          have hs1 := TimeAxis.toReal_le_toReal.mpr hs.1
          have hs2 := TimeAxis.toReal_le_toReal.mpr hs.2
          rw [TimeAxis.toReal_zero] at hs2
          have ht_ge : -L ≤ TimeAxis.toReal q.1 := by
            have := neg_le_neg ((neg_le_abs (TimeAxis.toReal q.1)).trans hrt_le)
            simpa using this
          constructor <;> linarith
        refine (LocLp.norm_intervalIntegral_le_seminorm _ ht0 hL hsub).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (LocLp.seminorm_nonneg _ _ _)
        refine Real.rpow_le_rpow (by linarith [TimeAxis.toReal_le_toReal.mpr ht0]) ?_ hexp_nonneg
        rw [TimeAxis.toReal_zero, zero_sub]
        exact (neg_le_abs _).trans hrt_le
    have hC_ge : L ^ (1 - 1 / p) ≤ C := by dsimp [C]; linarith
    have hdist_lt : dist q.2.2 q₀.2.2 < (ε / 3) / C :=
      hq_g.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc ‖LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1‖
        ≤ L ^ (1 - 1 / p) * LocLp.seminorm L hL (q.2.2 - q₀.2.2) := h_int_le
      _ ≤ C * dist q.2.2 q₀.2.2 :=
          mul_le_mul hC_ge hsem_le (LocLp.seminorm_nonneg _ _ _) hC.le
      _ < C * ((ε / 3) / C) := mul_lt_mul_of_pos_left hdist_lt hC
      _ = ε / 3 := mul_div_cancel₀ _ hC.ne'
  rw [dist_eq_norm, hdiff]
  rw [dist_eq_norm] at hterm3
  calc ‖(q.2.1 - q₀.2.1) + LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1 +
          ((q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q.1) -
            (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1))‖
      ≤ ‖(q.2.1 - q₀.2.1) + LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1‖ +
          ‖(q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q.1) -
            (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1)‖ := norm_add_le _ _
    _ ≤ (‖q.2.1 - q₀.2.1‖ + ‖LocLp.intervalIntegral (q.2.2 - q₀.2.2) 0 q.1‖) +
          ‖(q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q.1) -
            (q₀.2.1 + LocLp.intervalIntegral q₀.2.2 0 q₀.1)‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ = ε := by ring

/-- Skew-product flow $\pi(t, (v, \psi)) = (\phi(t, v, \psi), \sigma(t, \psi))$ on
$E \times H(f)$, where $H(f) = \overline{\mathcal{O}_\sigma(f)}$ (Section 3.2, `thP1`). -/
noncomputable def skewProductFlow (f : LocLp E p T) :
    Flow T (E × closure (LocLp.shiftFlow.orbit f)) where
  toFun t x :=
    (cocyclePrimitive t x.1 x.2.1,
      ⟨LocLp.translate t x.2.1, (LocLp.shiftFlow.isInvariant_orbit f).closure t x.2.2⟩)
  cont' := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_cocyclePrimitive.comp
        (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    · refine Continuous.subtype_mk ?_ _
      exact LocLp.shiftFlow.continuous continuous_fst
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  map_add' t₁ t₂ x := by
    ext1
    · exact cocyclePrimitive_add t₁ t₂ x.1 x.2.1
    · ext1
      exact LocLp.translate_add t₁ t₂ x.2.1
  map_zero' x := by
    ext1
    · exact cocyclePrimitive_zero x.1 x.2.1
    · ext1
      exact LocLp.translate_zero x.2.1

/-- Tube-lemma uniform continuity in the fiber coordinate for a continuous flow $\psi$ on a
compact time interval `Icc 0 l`: for every $z \in Y_0$ and $\eta > 0$ there exists $\delta > 0$
such that $\mathrm{dist}(w, z) < \delta \implies \forall s \in [0, l],\;
\mathrm{dist}(\psi_s(w), \psi_s(z)) < \eta$. -/
private lemma exists_delta_forall_mem_Icc_flow
    {Y₀ : Type*} [MetricSpace Y₀] (ψ : Flow T Y₀) (l : T) (z : Y₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc (0 : T) l, ∀ w : Y₀, dist w z < δ → dist (ψ s w) (ψ s z) < η := by
  have hcont_prod : Continuous (fun q : T × Y₀ ↦ ψ q.1 q.2) :=
    ψ.continuous continuous_fst continuous_snd
  have hex_nbhd : ∀ s : T, ∃ (U : Set T) (δs : ℝ),
      IsOpen U ∧ s ∈ U ∧ 0 < δs ∧
      ∀ s' ∈ U, ∀ w : Y₀, dist w z < δs → dist (ψ s' w) (ψ s' z) < η := by
    intro s
    have hc : ContinuousAt (fun q : T × Y₀ ↦ dist (ψ q.1 q.2) (ψ q.1 z)) (s, z) :=
      ((hcont_prod).dist (hcont_prod.comp (continuous_fst.prodMk continuous_const))).continuousAt
    have h0 : dist (ψ (s, z).1 (s, z).2) (ψ (s, z).1 z) < η := by
      simp [hη]
    have hmem : {q : T × Y₀ | dist (ψ q.1 q.2) (ψ q.1 z) < η} ∈ 𝓝 (s, z) :=
      (isOpen_lt ((hcont_prod).dist (hcont_prod.comp (continuous_fst.prodMk continuous_const)))
        continuous_const).mem_nhds h0
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hmem
    obtain ⟨U, hUsub, hUopen, hsU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨δs, hδspos, hball⟩ := Metric.mem_nhds_iff.mp hV₀
    refine ⟨U, δs, hUopen, hsU, hδspos, fun s' hs' w hw ↦ ?_⟩
    exact hsub (mk_mem_prod (hUsub hs') (hball hw))
  choose U δs hUopen hsU hδspos hUprop using hex_nbhd
  obtain ⟨F, hFcov⟩ := (isCompact_Icc_timeAxis (0 : T) l).elim_nhds_subcover U
    (fun s _ ↦ (hUopen s).mem_nhds (hsU s))
  by_cases hFe : F.Nonempty
  · set δ : ℝ := F.inf' hFe δs
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hFe).mpr fun s _ ↦ hδspos s
    refine ⟨δ, hδpos, fun s hs w hw ↦ ?_⟩
    obtain ⟨s₀, hs₀F, hsU₀⟩ := mem_iUnion₂.mp (hFcov.2 hs)
    exact hUprop s₀ s hsU₀ w (hw.trans_le (Finset.inf'_le δs hs₀F))
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨1, zero_lt_one, fun s hs _ _ ↦ ?_⟩
    have hmem := hFcov.2 hs
    simp [hFe] at hmem

/-- For any continuous flow $\psi$ on a metric space $Y_0$ over a `TimeAxis T`, if $y_0 \in Y_0$ is
recurrent (`ψ.IsRecurrentPt y₀`), then its hull $H(y_0) = \overline{\mathcal{O}_\psi(y_0)}$ is a
compact minimal set of $\psi$. -/
theorem isMinimalSet_closure_orbit_of_isRecurrentPt
    {Y₀ : Type*} [MetricSpace Y₀] {ψ : Flow T Y₀} {y₀ : Y₀}
    (hy₀ : ψ.IsRecurrentPt y₀) :
    ψ.IsMinimalSet (closure (ψ.orbit y₀)) := by
  obtain ⟨M, hMsub, hMmin⟩ := Flow.exists_isMinimalSet_subset_of_isCompact
    hy₀.2 (ψ.nonempty_orbit y₀).closure (ψ.isInvariant_orbit y₀).closure
  have hy₀_mem : y₀ ∈ M := by
    rw [← hMmin.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, hl, hdense⟩ := hy₀.1 (ε / 2) (half_pos hε)
    obtain ⟨z, hzM⟩ := hMmin.nonempty
    obtain ⟨δ, hδpos, hδunif⟩ := exists_delta_forall_mem_Icc_flow ψ l z (half_pos hε)
    obtain ⟨w, ⟨t₀, rfl⟩, hwz⟩ := Metric.mem_closure_iff.mp (hMsub hzM) δ hδpos
    obtain ⟨p, ⟨ht₀p, hpt₀l⟩, hp_ret⟩ := hdense t₀
    have hdiff_nonneg : 0 ≤ TimeAxis.toReal p - TimeAxis.toReal t₀ :=
      sub_nonneg.mpr (TimeAxis.toReal_le_toReal.mpr ht₀p)
    obtain ⟨s, hs⟩ := TimeAxis.surj_nonneg (T := T)
      (TimeAxis.toReal p - TimeAxis.toReal t₀) hdiff_nonneg
    have hs0 : 0 ≤ s := TimeAxis.toReal_le_toReal.mp (by
      rw [TimeAxis.toReal_zero, hs]
      exact hdiff_nonneg)
    have hsl : s ≤ l := TimeAxis.toReal_le_toReal.mp (by
      have hle := TimeAxis.toReal_le_toReal.mpr hpt₀l
      rw [TimeAxis.toReal_add] at hle
      linarith)
    have ht₀s : t₀ + s = p := TimeAxis.toReal_injective (by
      rw [TimeAxis.toReal_add, hs]
      ring)
    refine ⟨ψ s z, hMmin.isInvariant s hzM, ?_⟩
    have h1 : dist (ψ s (ψ t₀ y₀)) (ψ s z) < ε / 2 :=
      hδunif s ⟨hs0, hsl⟩ (ψ t₀ y₀) (by rwa [dist_comm])
    have h2 : dist (ψ s (ψ t₀ y₀)) y₀ < ε / 2 := by
      rw [← ψ.map_add, add_comm s t₀, ht₀s]
      exact hp_ret
    calc dist y₀ (ψ s z) = dist (ψ s z) y₀ := dist_comm _ _
      _ ≤ dist (ψ s z) (ψ s (ψ t₀ y₀)) + dist (ψ s (ψ t₀ y₀)) y₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) h2
      _ = ε := add_halves ε
  have hcl_sub : closure (ψ.orbit y₀) ⊆ M :=
    closure_minimal (by rintro _ ⟨t, rfl⟩; exact hMmin.isInvariant t hy₀_mem) hMmin.isClosed
  rwa [Subset.antisymm hcl_sub hMsub]

/-- **Theorem `thP1` (Shcherbakov strong comparability for recurrent functions)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is recurrent in `LocLp.shiftFlow`, then every precompact
primitive $F \in C(T, E)$ of $f$ is strongly comparable by the character of recurrence with $f$,
i.e., $\mathfrak{M}_f \subseteq \mathfrak{M}_F$. -/
theorem isStronglyRecurrenceComparable_primitive_of_isRecurrentPt
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf : LocLp.shiftFlow.IsRecurrentPt f) :
    IsFlowStronglyRecurrenceComparable continuousMapShiftFlow
      (LocLp.shiftFlow (E := E) (p := p) (T := T)) F f := by
  let Y : Set (LocLp E p T) := closure (LocLp.shiftFlow.orbit f)
  have hYmin : LocLp.shiftFlow.IsMinimalSet Y := isMinimalSet_closure_orbit_of_isRecurrentPt hf
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hf.2
  let π : Flow T (E × Y) := skewProductFlow f
  let y₀ : Y := ⟨f, subset_closure (LocLp.shiftFlow.mem_orbit_self f)⟩
  let x₀ : E × Y := (F 0, y₀)
  have hπ_x₀ : ∀ t : T, π t x₀ =
      (F t, ⟨LocLp.translate t f, (LocLp.shiftFlow.isInvariant_orbit f).closure t y₀.2⟩) := by
    intro t
    ext1
    · change F 0 + LocLp.intervalIntegral f 0 t = F t
      exact (hprim t).symm
    · rfl
  have hK_cpt : IsCompact (closure (π.orbit x₀)) := by
    refine (hFcpt.prod (isCompact_univ (X := Y))).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hFcpt.isClosed.prod isClosed_univ))
    rintro _ ⟨t, rfl⟩
    change π t x₀ ∈ closure (range F) ×ˢ univ
    rw [hπ_x₀ t]
    exact ⟨subset_closure ⟨t, rfl⟩, mem_univ _⟩
  obtain ⟨M, hMsub, hMmin⟩ := Flow.exists_isMinimalSet_subset_of_isCompact
    hK_cpt (π.nonempty_orbit x₀).closure (π.isInvariant_orbit x₀).closure
  have hM_cpt : IsCompact M := hK_cpt.of_isClosed_subset hMmin.isClosed hMsub
  have hproj_M : Prod.snd '' M = (univ : Set Y) := by
    have hImg_cpt : IsCompact (Prod.snd '' M) := hM_cpt.image continuous_snd
    have hSub_Y : Subtype.val '' (Prod.snd '' M) ⊆ Y := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hImg_cl : IsClosed (Subtype.val '' (Prod.snd '' M)) :=
      (hImg_cpt.image continuous_subtype_val).isClosed
    have hImg_ne : (Subtype.val '' (Prod.snd '' M)).Nonempty :=
      (hMmin.nonempty.image Prod.snd).image Subtype.val
    have hImg_inv : IsInvariant LocLp.shiftFlow (Subtype.val '' (Prod.snd '' M)) := by
      rintro t _ ⟨_, ⟨x, hxM, rfl⟩, rfl⟩
      exact ⟨(π t x).2, ⟨π t x, hMmin.isInvariant t hxM, rfl⟩, rfl⟩
    have heqY := hYmin.eq_of_subset hSub_Y hImg_cl hImg_ne hImg_inv
    ext y
    simp only [mem_image, mem_univ, iff_true]
    have hy : y.1 ∈ Subtype.val '' (Prod.snd '' M) := heqY.symm ▸ y.2
    obtain ⟨y', hy', hy'_eq⟩ := hy
    exact Subtype.ext hy'_eq ▸ hy'
  have hfiber_uniq : ∀ (y : Y) (u₁ u₂ : E), (u₁, y) ∈ M → (u₂, y) ∈ M → u₁ = u₂ := by
    intro y u₁ u₂ hx₁ hx₂
    have hcomp_i : ∀ u : E, (u, y) ∈ M →
        LocLp.shiftFlow.returnSeqs y.1 ⊆ π.returnSeqs (u, y) := by
      intro u hux w hw
      let G : C(T, E) := ⟨fun t ↦ cocyclePrimitive t u y.1, LocLp.continuous_primitive y.1 u⟩
      have hGprim : ∀ t : T, G t = G 0 + LocLp.intervalIntegral y.1 0 t := fun t ↦ by
        simp [G, cocyclePrimitive]
      have hGcpt : IsCompact (closure (range G)) := by
        refine (hM_cpt.image continuous_fst).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (hM_cpt.image continuous_fst).isClosed)
        rintro _ ⟨t, rfl⟩
        exact ⟨π t (u, y), hMmin.isInvariant t hux, rfl⟩
      have hwG : w ∈ flowReturnSeqs continuousMapShiftFlow G :=
        isRecurrenceComparable_primitive_of_precompact hGprim hGcpt hw
      have hwG₀ : Tendsto (fun n : ℕ ↦ cocyclePrimitive (w n) u y.1) atTop (𝓝 u) := by
        have h0 := (continuous_eval_const (0 : T)).continuousAt.tendsto.comp hwG
        have hG0 : G 0 = u := by simp [G, cocyclePrimitive]
        rw [show 𝓝 (G 0) = 𝓝 u by rw [hG0]] at h0
        refine h0.congr fun n ↦ ?_
        change continuousMapTranslate (w n) G 0 = cocyclePrimitive (w n) u y.1
        simp [G, cocyclePrimitive, continuousMapTranslate_apply]
      exact hwG₀.prodMk_nhds (tendsto_subtype_rng.mpr hw)
    have hx₂_mem_cl : (u₂, y) ∈ closure (π.orbit (u₁, y)) :=
      hMmin.closure_orbit_eq hx₁ ▸ hx₂
    obtain ⟨tbar, htbar⟩ := mem_closure_iff_seq_limit.mp hx₂_mem_cl
    choose w hw_eq using fun n ↦ (π.mem_orbit_iff).mp (htbar.1 n)
    have hw_lim : Tendsto (fun n : ℕ ↦ π (w n) (u₁, y)) atTop (𝓝 (u₂, y)) := by
      simpa only [hw_eq] using htbar.2
    have hw_y : w ∈ LocLp.shiftFlow.returnSeqs y.1 := by
      have h2 := continuous_snd.continuousAt.tendsto.comp hw_lim
      exact tendsto_subtype_rng.mp h2
    have hw_x₁ : Tendsto (fun n : ℕ ↦ π (w n) (u₁, y)) atTop (𝓝 (u₁, y)) :=
      hcomp_i u₁ hx₁ hw_y
    have heq_x : (u₂, y) = (u₁, y) := tendsto_nhds_unique hw_lim hw_x₁
    exact (Prod.mk.inj heq_x).1.symm
  have hx₀_mem_M : x₀ ∈ M := by
    have hy₀_img : y₀ ∈ Prod.snd '' M := hproj_M.symm ▸ mem_univ y₀
    obtain ⟨x', hx'M, hx'_snd⟩ := hy₀_img
    have hx'_cl : (x'.1, y₀) ∈ closure (π.orbit x₀) := by
      have : x' = (x'.1, y₀) := Prod.ext rfl hx'_snd
      exact hMsub (this ▸ hx'M)
    obtain ⟨sseq, hsseq⟩ := mem_closure_iff_seq_limit.mp hx'_cl
    choose s hs_eq using fun n ↦ (π.mem_orbit_iff).mp (hsseq.1 n)
    have hs_lim : Tendsto (fun n : ℕ ↦ π (s n) x₀) atTop (𝓝 (x'.1, y₀)) := by
      simpa only [hs_eq] using hsseq.2
    have hs_ret : s ∈ LocLp.shiftFlow.returnSeqs f :=
      tendsto_subtype_rng.mp (continuous_snd.continuousAt.tendsto.comp hs_lim)
    have hs_F : Tendsto (fun n : ℕ ↦ F (s n)) atTop (𝓝 x'.1) := by
      have h1 := continuous_fst.continuousAt.tendsto.comp hs_lim
      refine h1.congr fun n ↦ ?_
      change (π (s n) x₀).1 = F (s n)
      rw [hπ_x₀ (s n)]
    obtain ⟨C, hC⟩ := hFcpt.isBounded.exists_norm_le
    have hx'_eq : x'.1 = F 0 := sub_eq_zero.mp <|
      primitive_returnSeq_limit_eq_zero hprim
        ⟨C, fun t ↦ hC (F t) (subset_closure ⟨t, rfl⟩)⟩ hs_ret (hs_F.sub tendsto_const_nhds)
    have heq_x' : (x'.1, y₀) = x₀ := Prod.ext hx'_eq rfl
    have heq_x'' : x' = (x'.1, y₀) := Prod.ext rfl hx'_snd
    exact heq_x' ▸ heq_x'' ▸ hx'M
  intro u ⟨gLim, hgLim⟩
  have hgLim_mem : gLim ∈ Y :=
    mem_closure_of_tendsto hgLim (Eventually.of_forall fun n ↦ LocLp.shiftFlow.mem_orbit f (u n))
  let yLim : Y := ⟨gLim, hgLim_mem⟩
  obtain ⟨xLim, hxLim_M, hxLim_snd⟩ := hproj_M.symm ▸ mem_univ yLim
  let vLim : E := xLim.1
  have hvLim_mem : (vLim, yLim) ∈ M := by
    have : xLim = (vLim, yLim) := Prod.ext rfl hxLim_snd
    rwa [← this]
  let GLim : C(T, E) := ⟨fun t ↦ cocyclePrimitive t vLim gLim, LocLp.continuous_primitive gLim vLim⟩
  have hGLim_prim : ∀ t : T, GLim t = GLim 0 + LocLp.intervalIntegral gLim 0 t := fun t ↦ by
    simp [GLim, cocyclePrimitive]
  refine ⟨GLim, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  have hns_mem : ∀ k : ℕ, π (u (ns k)) x₀ ∈ M := fun k ↦ hMmin.isInvariant (u (ns k)) hx₀_mem_M
  obtain ⟨zLim, hzLim_M, φ, hφ_mono, hzLim⟩ := hM_cpt.tendsto_subseq hns_mem
  have hφ_g : Tendsto (fun j : ℕ ↦ LocLp.translate (u (ns (φ j))) f) atTop (𝓝 gLim) :=
    hgLim.comp (hns.comp hφ_mono.tendsto_atTop)
  have hφ_y : Tendsto (fun j : ℕ ↦ (π (u (ns (φ j))) x₀).2) atTop (𝓝 zLim.2) :=
    continuous_snd.continuousAt.tendsto.comp hzLim
  have hzLim_snd : zLim.2 = yLim := tendsto_nhds_unique hφ_y (tendsto_subtype_rng.mpr hφ_g)
  have hzLim_fst : zLim.1 = vLim := by
    have hzLim_pair : (zLim.1, yLim) ∈ M := by
      have : zLim = (zLim.1, yLim) := Prod.ext rfl hzLim_snd
      rwa [← this]
    exact hfiber_uniq yLim zLim.1 vLim hzLim_pair hvLim_mem
  have hφ_F : Tendsto (fun j : ℕ ↦ F (u (ns (φ j)))) atTop (𝓝 (GLim 0)) := by
    have h1 := continuous_fst.continuousAt.tendsto.comp hzLim
    rw [hzLim_fst] at h1
    have hGLim0 : GLim 0 = vLim := by simp [GLim, cocyclePrimitive]
    rw [hGLim0]
    refine h1.congr fun j ↦ ?_
    change (π (u (ns (φ j))) x₀).1 = F (u (ns (φ j)))
    rw [hπ_x₀ (u (ns (φ j)))]
  exact ⟨φ, tendsto_continuousMapTranslate_primitive hprim hGLim_prim hφ_F hφ_g⟩

/-- **Corollary `corP2.1` (continuous equivariant cocycle section on $H(f)$ and $\omega_f$)**:
under the hypotheses of Theorem `thP1`, for every precompact primitive $F$ of $f$ there exists a
continuous mapping $\nu \colon H(f) \to E$ (hence also on $\omega^+(f) \subseteq H(f)$) with
$\nu(f) = F(0)$ and $\phi(t, \nu(\psi), \psi) = \nu(\psi^t)$ for all
$(t, \psi) \in T \times H(f)$. -/
theorem exists_continuous_cocycleSection_of_isRecurrentPt
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf : LocLp.shiftFlow.IsRecurrentPt f) :
    ∃ ν : closure (LocLp.shiftFlow.orbit f) → E,
      Continuous ν ∧
      ν ⟨f, subset_closure (LocLp.shiftFlow.mem_orbit_self f)⟩ = F 0 ∧
      ∀ (t : T) (ψ : closure (LocLp.shiftFlow.orbit f)),
        cocyclePrimitive t (ν ψ) ψ.1 =
          ν ⟨LocLp.translate t ψ.1, (LocLp.shiftFlow.isInvariant_orbit f).closure t ψ.2⟩ := by
  have hcomp := isStronglyRecurrenceComparable_primitive_of_isRecurrentPt hprim hFcpt hf
  let Y : Set (LocLp E p T) := closure (LocLp.shiftFlow.orbit f)
  let Y_flow : Flow T Y := LocLp.shiftFlow.restrict (LocLp.shiftFlow.isInvariant_orbit f).closure
  let π : Flow T (E × Y) := skewProductFlow f
  have hf_mem : f ∈ Y := subset_closure (LocLp.shiftFlow.mem_orbit_self f)
  let y₀ : Y := ⟨f, hf_mem⟩
  let x₀ : E × Y := (F 0, y₀)
  have hcomp_π : Flow.IsStronglyRecurrenceComparable π Y_flow x₀ y₀ := by
    intro u ⟨yLim, hyLim⟩
    have hu_f : u ∈ flowConvSeqs LocLp.shiftFlow f :=
      ⟨yLim.1, continuous_subtype_val.continuousAt.tendsto.comp hyLim⟩
    obtain ⟨GLim, hGLim⟩ := hcomp hu_f
    refine ⟨(GLim 0, yLim), ?_⟩
    have h0 := (continuous_eval_const (0 : T)).continuousAt.tendsto.comp hGLim
    have h0' : Tendsto (fun n : ℕ ↦ F (u n)) atTop (𝓝 (GLim 0)) := by
      refine h0.congr fun n ↦ ?_
      change continuousMapTranslate (u n) F 0 = F (u n)
      simp [continuousMapTranslate_apply]
    refine (h0'.prodMk_nhds hyLim).congr fun n ↦ ?_
    exact Prod.ext (hprim (u n)) rfl
  obtain ⟨h, hcont, hxy, hsemi⟩ := hcomp_π.exists_continuous_semiconj
  have hy₀_cl : y₀ ∈ closure (Y_flow.orbit y₀) := subset_closure (Y_flow.mem_orbit_self y₀)
  have hY_all : ∀ ψ : Y, ψ ∈ closure (Y_flow.orbit y₀) := by
    intro ψ
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp ψ.2
    choose u hu using fun n ↦ (LocLp.shiftFlow.mem_orbit_iff).mp (hw_mem n)
    refine mem_closure_of_tendsto (f := fun n ↦ Y_flow (u n) y₀)
      (tendsto_subtype_rng.mpr (hw_lim.congr fun n ↦ (hu n).symm))
      (Eventually.of_forall fun n ↦ Y_flow.mem_orbit y₀ (u n))
  let emb : Y → closure (Y_flow.orbit y₀) := fun ψ ↦ ⟨ψ, hY_all ψ⟩
  have hemb_cont : Continuous emb := continuous_id.subtype_mk hY_all
  let ν : Y → E := fun ψ ↦ (h (emb ψ)).1.1
  refine ⟨ν, continuous_fst.comp (continuous_subtype_val.comp (hcont.comp hemb_cont)), ?_, ?_⟩
  · change (h ⟨y₀, hy₀_cl⟩).1.1 = F 0
    rw [hxy hy₀_cl]
  · intro t ψ
    have hsemi_t := hsemi t (emb ψ)
    have h_inv : Y_flow t ψ ∈ closure (Y_flow.orbit y₀) :=
      (Y_flow.isInvariant_orbit y₀).closure t (hY_all ψ)
    have h_eq : (⟨Y_flow t ψ, h_inv⟩ : closure (Y_flow.orbit y₀)) =
        ⟨Y_flow t (emb ψ).1, (Y_flow.isInvariant_orbit y₀).closure t (hY_all ψ)⟩ := rfl
    have hrhs : ν ⟨LocLp.translate t ψ.1,
        (LocLp.shiftFlow.isInvariant_orbit f).closure t ψ.2⟩ =
        (π t (h (emb ψ)).1).1 := by
      change (h ⟨Y_flow t ψ, h_inv⟩).1.1 = (π t (h (emb ψ)).1).1
      rw [h_eq, hsemi_t]
    have hsnd : (h (emb ψ)).1.2 = ψ := by
      have hagree : ∀ q : closure (Y_flow.orbit y₀), (h q).1.2 = q.1 := by
        have hcl : IsClosed {q : closure (Y_flow.orbit y₀) | (h q).1.2 = q.1} :=
          isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp hcont))
            continuous_subtype_val
        have hdense : ∀ s : T, (⟨Y_flow s y₀, subset_closure (Y_flow.mem_orbit y₀ s)⟩ :
            closure (Y_flow.orbit y₀)) ∈ {q : closure (Y_flow.orbit y₀) | (h q).1.2 = q.1} := by
          intro s
          change (h ⟨Y_flow s y₀, subset_closure (Y_flow.mem_orbit y₀ s)⟩).1.2 = Y_flow s y₀
          have hs := hsemi s ⟨y₀, hy₀_cl⟩
          rw [hxy hy₀_cl] at hs
          exact congrArg Prod.snd hs
        have hsub_all : (univ : Set (closure (Y_flow.orbit y₀))) ⊆
            {q : closure (Y_flow.orbit y₀) | (h q).1.2 = q.1} := by
          rintro q _
          obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp q.2
          choose s hs using fun n ↦ (Y_flow.mem_orbit_iff).mp (hw_mem n)
          refine hcl.mem_of_tendsto (b := atTop) (f := fun n ↦
              (⟨Y_flow (s n) y₀, subset_closure (Y_flow.mem_orbit y₀ (s n))⟩ :
                closure (Y_flow.orbit y₀))) ?_ (Eventually.of_forall fun n ↦ hdense (s n))
          rw [tendsto_subtype_rng]
          exact hw_lim.congr fun n ↦ (hs n).symm
        exact fun q ↦ hsub_all (mem_univ q)
      exact hagree (emb ψ)
    calc cocyclePrimitive t (ν ψ) ψ.1
        = cocyclePrimitive t (h (emb ψ)).1.1 (h (emb ψ)).1.2.1 := by
          rw [hsnd]
      _ = (π t (h (emb ψ)).1).1 := rfl
      _ = ν ⟨LocLp.translate t ψ.1,
            (LocLp.shiftFlow.isInvariant_orbit f).closure t ψ.2⟩ := hrhs.symm

private lemma isCompact_closure_orbit_of_isAlmostPeriodicPt
    {f : LocLp E p T} (hf_ap : LocLp.shiftFlow.IsAlmostPeriodicPt f) :
    IsCompact (closure (LocLp.shiftFlow.orbit f)) := by
  have htb : TotallyBounded (LocLp.shiftFlow.orbit f) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨l, hl_pos, hl_dense⟩ := hf_ap (ε / 2) (half_pos hε)
    have hK_cpt : IsCompact ((fun r : T ↦ LocLp.shiftFlow r f) '' Icc (0 : T) l) :=
      (isCompact_Icc_timeAxis (0 : T) l).image
        (LocLp.shiftFlow.continuous continuous_id continuous_const)
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp hK_cpt.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hex_r : ∃ r ∈ Icc (0 : T) l,
        dist (LocLp.shiftFlow s f) (LocLp.shiftFlow r f) < ε / 2 := by
      by_cases hs : 0 ≤ s ∧ s ≤ l
      · exact ⟨s, hs, by simpa using half_pos hε⟩
      · have hex_a : ∃ a : T, a + l = s := by
          by_cases hls : l < s
          · obtain ⟨a, ha⟩ := TimeAxis.surj_nonneg (T := T)
              (TimeAxis.toReal s - TimeAxis.toReal l)
              (sub_nonneg.mpr (TimeAxis.toReal_le_toReal.mpr hls.le))
            exact ⟨a, TimeAxis.toReal_injective
              (by rw [TimeAxis.toReal_add, ha, sub_add_cancel])⟩
          · have hs_neg : s < 0 := by
              by_contra h0s
              exact hs ⟨not_lt.mp h0s, not_lt.mp hls⟩
            rcases TimeAxis.twoSided_or_nonneg (T := T) with h2 | hpos
            · obtain ⟨a, ha⟩ := h2 (TimeAxis.toReal s - TimeAxis.toReal l)
              exact ⟨a, TimeAxis.toReal_injective
                (by rw [TimeAxis.toReal_add, ha, sub_add_cancel])⟩
            · exfalso
              have := hpos s
              have hlt := TimeAxis.toReal_lt_toReal.mpr hs_neg
              rw [TimeAxis.toReal_zero] at hlt
              linarith
        obtain ⟨a, ha⟩ := hex_a
        obtain ⟨τ, ⟨haτ, hτs⟩, hτP⟩ := hl_dense a
        rw [ha] at hτs
        have hsr_nonneg : 0 ≤ TimeAxis.toReal s - TimeAxis.toReal τ :=
          sub_nonneg.mpr (TimeAxis.toReal_le_toReal.mpr hτs)
        obtain ⟨r, hr⟩ := TimeAxis.surj_nonneg (T := T)
          (TimeAxis.toReal s - TimeAxis.toReal τ) hsr_nonneg
        have hr0 : 0 ≤ r := TimeAxis.toReal_le_toReal.mp
          (by rw [TimeAxis.toReal_zero, hr]; exact hsr_nonneg)
        have hrl : r ≤ l := TimeAxis.toReal_le_toReal.mp <| by
          have ha_real : TimeAxis.toReal a + TimeAxis.toReal l = TimeAxis.toReal s := by
            rw [← TimeAxis.toReal_add, ha]
          linarith [TimeAxis.toReal_le_toReal.mpr haτ]
        have hrs : r + τ = s := TimeAxis.toReal_injective
          (by rw [TimeAxis.toReal_add, hr, sub_add_cancel])
        refine ⟨r, ⟨hr0, hrl⟩, ?_⟩
        rw [← hrs]
        exact hτP r
    obtain ⟨r, hr, hsr⟩ := hex_r
    obtain ⟨y, hy, hry⟩ := by
      simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using ht_cov ⟨r, hr, rfl⟩
    refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hsr hry).trans_eq (add_halves ε))
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_closure.mpr htb, isClosed_closure.isComplete⟩

/-- **Corollary `corP2.01` (almost periodicity of precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ almost periodic, then every precompact primitive
$F \in C(T, E)$ of $f$ is Bohr almost periodic (`IsContinuousAlmostPeriodic`). -/
theorem isAlmostPeriodic_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf_ap : LocLp.shiftFlow.IsAlmostPeriodicPt f) :
    IsContinuousAlmostPeriodic F := by
  have hf_cpt : IsCompact (closure (LocLp.shiftFlow.orbit f)) :=
    isCompact_closure_orbit_of_isAlmostPeriodicPt hf_ap
  have hf_ar : LocLp.shiftFlow.IsAlmostRecurrentPt f := fun ε hε ↦
    (hf_ap ε hε).mono fun p hp ↦ by simpa [LocLp.shiftFlow.map_zero_apply] using hp 0
  obtain ⟨ν, hν_cont, hν₀, hν_cocycle⟩ :=
    exists_continuous_cocycleSection_of_isRecurrentPt hprim hFcpt ⟨hf_ar, hf_cpt⟩
  have : CompactSpace (closure (LocLp.shiftFlow.orbit f)) :=
    isCompact_iff_compactSpace.mp hf_cpt
  have hν_uc : UniformContinuous ν := CompactSpace.uniformContinuous_of_continuous hν_cont
  have hf_mem : f ∈ closure (LocLp.shiftFlow.orbit f) :=
    subset_closure (LocLp.shiftFlow.mem_orbit_self f)
  intro ε hε
  obtain ⟨δ, hδpos, hδunif⟩ := Metric.uniformContinuous_iff.mp hν_uc ε hε
  refine (hf_ap δ hδpos).mono fun p hp t ↦ ?_
  have h1 : F (t + p) =
      ν ⟨LocLp.translate (t + p) f,
        (LocLp.shiftFlow.isInvariant_orbit f).closure (t + p) hf_mem⟩ := by
    have := hν_cocycle (t + p) ⟨f, hf_mem⟩
    rw [hν₀] at this
    exact (hprim (t + p)).trans this
  have h2 : F t =
      ν ⟨LocLp.translate t f, (LocLp.shiftFlow.isInvariant_orbit f).closure t hf_mem⟩ := by
    have := hν_cocycle t ⟨f, hf_mem⟩
    rw [hν₀] at this
    exact (hprim t).trans this
  rw [← dist_eq_norm, h1, h2]
  exact hδunif (hp t)

/-- **Corollary `corP2.01` (recurrence of precompact primitives)**: if
$f \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ recurrent, then every precompact primitive
$F \in C(T, E)$ of $f$ is recurrent (`IsContinuousRecurrent`). -/
theorem isRecurrent_primitive
    {f : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral f 0 t)
    (hFcpt : IsCompact (closure (range F)))
    (hf : LocLp.shiftFlow.IsRecurrentPt f) :
    IsContinuousRecurrent F :=
  ⟨isAlmostRecurrent_primitive hprim hFcpt hf.1, isLagrangeStable_primitive hprim hf.2 hFcpt⟩

end RecurrencePrimitives

end Papers.arxiv_2603_07503
