module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPDiscretizationBridge

/-!
# Infinite-Horizon Belief-MDP and POMDP Value Bridge (Sections 4.2 and 4.5)

Bridges shifted POMDP trajectory values (`pomdpTailValue`) under admissible policies and
history-dependent belief-MDP policies (`mdpHistValue`, `belPolicyValue`, `belOptValue`), and
constructs measurable stationary $\varepsilon$-optimal belief-MDP policies
(`exists_stationary_delta_opt_belPolicy`) supporting Sections 4.2 and 4.5 of `arXiv:2601.00151v1`
under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Sections
  4.2 and 4.5.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

section StationaryHistHelpers

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- History-dependent MDP policy wrapping a stationary Markov kernel `γ`. -/
noncomputable def stationaryHistPolicy {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (γ : Kernel S U) [IsMarkovKernel γ] : HistPolicy S U where
  step t := γ.comap (fun p ↦ p.1 (Fin.last t)) (by fun_prop)

private lemma mdpHistLaw_stationaryHistPolicy_map_eval {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (η : Kernel (S × U) S) [IsMarkovKernel η] (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (γ : Kernel S U) [IsMarkovKernel γ] (t : ℕ) :
    (mdpHistLaw η ν₀ (stationaryHistPolicy γ)).map (fun ω ↦ ω t) =
      (⇑((coupledStateKernel η γ : Kernel S S) ^ t) ∘ₘ ν₀) ⊗ₘ γ := by
  let P := mdpHistLaw η ν₀ (stationaryHistPolicy γ)
  induction t with
  | zero =>
    have h0 : P.map (fun ω ↦ ω 0) = ν₀ ⊗ₘ γ := by
      have h := mdpHistLaw_map_zero η ν₀ (stationaryHistPolicy γ)
      change P.map (fun ω ↦ ω 0) = ν₀ ⊗ₘ (((stationaryHistPolicy γ).step 0).comap
        (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) at h
      have hk : (((stationaryHistPolicy γ).step 0).comap
          (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) = γ := by
        ext s A _; rfl
      rwa [hk] at h
    change P.map (fun ω ↦ ω 0) = _; rw [h0, pow_zero]
    change ν₀ ⊗ₘ γ = ((Kernel.id : Kernel S S) ∘ₘ ν₀) ⊗ₘ γ; rw [Measure.id_comp]
  | succ t ih =>
    have hsnd := congrArg Measure.snd
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := t)
        (X := fun _ : ℕ ↦ S × U)
        (μ₀ := ν₀ ⊗ₘ (((stationaryHistPolicy γ).step 0).comap
          (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)))
        (κ := mdpHistStepKernel η (stationaryHistPolicy γ)))
    rw [Measure.snd_compProd] at hsnd; change _ = Measure.map Prod.snd _ at hsnd
    rw [Measure.map_map measurable_snd (by fun_prop), ← mdpHistLaw_def] at hsnd
    have hker : mdpHistStepKernel η (stationaryHistPolicy γ) t =
        ((Kernel.id ×ₖ γ) ∘ₖ η).comap (fun w : Π _ : Finset.Iic t, S × U ↦
          w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _) := by
      ext w A hA
      rw [mdpHistStepKernel_def, Kernel.compProd_apply hA, Kernel.comap_apply, Kernel.comap_apply,
        Kernel.comp_apply' _ _ _ hA]
      refine lintegral_congr_ae (.of_forall fun b ↦ ?_); dsimp only
      rw [Kernel.comap_apply]; dsimp only [stationaryHistPolicy]; rw [Kernel.comap_apply]
      dsimp only; rw [Fin.snoc_last, Kernel.id_prod_apply' γ b hA]
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    have := isMarkovKernel_coupledStateKernel_pow η γ (t + 1)
    change P.map (fun ω ↦ ω (t + 1)) = _
    rw [show P.map (fun ω ↦ ω (t + 1)) = Measure.map (Prod.snd ∘ fun a ↦
      (Preorder.frestrictLe t a, a (t + 1))) (mdpHistLaw η ν₀ (stationaryHistPolicy γ))
      from rfl, ← hsnd, hker]
    have hbind : ((Kernel.id ×ₖ γ ∘ₖ η).comap (fun w : Π _ : Finset.Iic t, S × U ↦
        w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ∘ₘ
        (P.map (Preorder.frestrictLe t)) =
        (Kernel.id ×ₖ γ ∘ₖ η) ∘ₘ (P.map (fun ω ↦ ω t)) := by
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        Measure.bind_apply hA (Kernel.aemeasurable _),
        show P.map (fun ω ↦ ω t) = (P.map (Preorder.frestrictLe t)).map
          (fun w : Π _ : Finset.Iic t, S × U ↦ w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) from
          (Measure.map_map (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t))
            (Preorder.measurable_frestrictLe t)).symm,
        lintegral_map (Kernel.measurable_coe _ hA) (measurable_pi_apply _)]; rfl
    rw [hbind, ih]; simp only [Measure.compProd_eq_comp_prod, Measure.comp_assoc]
    have hassoc : η ∘ₖ ((Kernel.id ×ₖ γ) ∘ₖ (coupledStateKernel η γ ^ t)) =
        coupledStateKernel η γ ∘ₖ (coupledStateKernel η γ ^ t) := by
      rw [← Kernel.comp_assoc, coupledStateKernel_def]
    rw [Kernel.comp_assoc (Kernel.id ×ₖ γ) η _, hassoc]
    exact congrArg (fun k ↦ ⇑(Kernel.id ×ₖ γ ∘ₖ k) ∘ₘ ν₀)
      (pow_succ' (coupledStateKernel η γ) t).symm

theorem mdpHistValue_stationaryHistPolicy_eq {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] {c : S → U → ℝ} (hc : Measurable (Function.uncurry c))
    {M : ℝ} (hM : ∀ s u, |c s u| ≤ M) (η : Kernel (S × U) S) [IsMarkovKernel η]
    (γ : Kernel S U) [IsMarkovKernel γ] (β : ℝ) (s₀ : S) :
    mdpHistValue c η (stationaryHistPolicy γ) β s₀ = mdpPolicyValue c η γ β s₀ := by
  rw [mdpHistValue_apply, mdpPolicyValue_apply]
  refine tsum_congr fun t ↦ congrArg (β ^ t * ·) ?_
  have := isMarkovKernel_coupledStateKernel_pow η γ t
  rw [show ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) (stationaryHistPolicy γ)) =
      ∫ ω, Function.uncurry c (ω t)
        ∂(mdpHistLaw η (Measure.dirac s₀) (stationaryHistPolicy γ)) from rfl,
    ← integral_map (measurable_pi_apply t).aemeasurable hc.aestronglyMeasurable,
    mdpHistLaw_stationaryHistPolicy_map_eval η (Measure.dirac s₀) γ t,
    Measure.integral_compProd (int_abs hc fun p ↦ hM p.1 p.2),
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

end StationaryHistHelpers

section BayesianFilterValueBridge

theorem integral_pomdpTrajLaw_cost_eq {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) (γ : AdmissiblePolicy Y U)
    (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk)
    (γ_hist : HistPolicy (BelState X Y U N) U)
    (hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      γ.step (N + t) (y, u) = γ_hist.step t
        (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
          (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
         fun j : Fin t ↦ u ⟨N + j.1, by omega⟩))
    (t : ℕ) :
    ∫ ω, P.c (ω (N + t)).1 (ω (N + t)).2.2 ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) =
      ∫ ω, finMemBelCost P N (ω t).1 (ω t).2
        ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist) := by
  let k := N + t
  let shiftC : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (P.c (p.1 (Fin.last k)) (p.2.2 (Fin.last k)) + M_c)
  have hm_cp : Measurable fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) ↦
      (p.1 (Fin.last k), p.2.2 (Fin.last k)) := by fun_prop
  have hm_c : Measurable fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) ↦
      P.c (p.1 (Fin.last k)) (p.2.2 (Fin.last k)) := P.measurable_c.comp hm_cp
  have hm_shiftC : Measurable shiftC := ENNReal.measurable_ofReal.comp (hm_c.add measurable_const)
  have hshift_nonneg : ∀ x u, 0 ≤ P.c x u + M_c := fun x u ↦ by
    linarith [(abs_le.mp (hc_bdd x u)).1]
  have hbel_nonneg : ∀ z u, 0 ≤ finMemBelCost P N z u + M_c := fun z u ↦ by
    linarith [(abs_le.mp (abs_finMemBelCost_le P N hc_bdd z u)).1]
  have hm_belC : Measurable fun p : BelState X Y U N × U ↦
      ENNReal.ofReal (finMemBelCost P N p.1 p.2 + M_c) :=
    ENNReal.measurable_ofReal.comp ((measurable_finMemBelCost P N hc_bdd).add measurable_const)
  have hl_eq : (∫⁻ ω, ENNReal.ofReal (P.c (ω k).1 (ω k).2.2 + M_c)
        ∂(pomdpTrajLaw P (μ₀ : Measure X) γ)) =
      ∫⁻ ω, ENNReal.ofReal (finMemBelCost P N (ω t).1 (ω t).2 + M_c)
        ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist) := by
    change ∫⁻ ω, shiftC (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)
        ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) = _
    rw [lintegral_pomdpTrajLaw_prefix P μ₀ γ k hm_shiftC]
    have hterm : ∀ u : Fin (k + 1) → U,
        (∫⁻ q, wPolicy γ k q.2 u * shiftC (q.1, q.2, u)
            ∂(openLoopStateObsKernel P k (μ₀, Fin.init u))) =
          ∫⁻ q, wPolicy γ k q.2 u * ENNReal.ofReal
              (finMemBelCost P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u))
                (u (Fin.last k)) + M_c)
            ∂(openLoopStateObsKernel P k (μ₀, Fin.init u)) := fun u ↦ by
      let G : (Fin (k + 1) → Y) → X → ℝ≥0∞ := fun y x ↦
        wPolicy γ k y u * ENNReal.ofReal (P.c x (u (Fin.last k)) + M_c)
      have hm_cG : Measurable fun p : (Fin (k + 1) → Y) × X ↦ P.c p.2 (u (Fin.last k)) :=
        P.measurable_c.comp (measurable_snd.prodMk measurable_const)
      have hm_G : Measurable (Function.uncurry G) :=
        ((measurable_wPolicy γ k u).comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp (hm_cG.add measurable_const))
      change ∫⁻ q, G q.2 (q.1 (Fin.last k)) ∂(openLoopStateObsKernel P k (μ₀, Fin.init u)) = _
      rw [lintegral_openLoopStateObsKernel_last_eq P N t μ₀ (Fin.init u) hm_G]
      have hinner : ∀ y : Fin (k + 1) → Y,
          (∫⁻ x, G y x ∂(filterKernel P N
            ((fwdPriorFin P μ₀ t (Nat.le_add_left t N) y (Fin.init u),
              fun j : Fin N ↦ (Fin.init u) ⟨t + j.1, by omega⟩),
             fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩))) =
            wPolicy γ k y u * ENNReal.ofReal
              (finMemBelCost P N (trajBelStateFin P μ₀ N t y (Fin.init u))
                (u (Fin.last k)) + M_c) := fun y ↦ by
        let z_t := trajBelStateFin P μ₀ N t y (Fin.init u)
        dsimp only [G]
        have hm_cx : Measurable fun x : X ↦ P.c x (u (Fin.last k)) :=
          P.measurable_c.comp (measurable_id.prodMk measurable_const)
        have hm_en : Measurable fun x : X ↦ ENNReal.ofReal (P.c x (u (Fin.last k)) + M_c) :=
          ENNReal.measurable_ofReal.comp (hm_cx.add measurable_const)
        rw [lintegral_const_mul _ hm_en]
        congr 1
        have hmu : (filterBelief P N z_t.1 z_t.2 : Measure X) =
            filterKernel P N
              ((fwdPriorFin P μ₀ t (Nat.le_add_left t N) y (Fin.init u),
                fun j : Fin N ↦ (Fin.init u) ⟨t + j.1, by omega⟩),
               fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩) := by
          rw [filterBelief_toMeasure]
          dsimp only [z_t]
          rw [trajBelStateFin_def]
        have hint_x : Integrable (fun x ↦ P.c x (u (Fin.last k)) + M_c)
            (filterBelief P N z_t.1 z_t.2 : Measure X) :=
          Integrable.of_bound (hm_cx.add measurable_const).aestronglyMeasurable (2 * M_c)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hshift_nonneg _ _)]
              linarith [(abs_le.mp (hc_bdd x (u (Fin.last k)))).2])
        rw [← hmu, ← ofReal_integral_eq_lintegral_ofReal hint_x
            (ae_of_all _ fun x ↦ hshift_nonneg x _),
          integral_add (Integrable.of_bound hm_cx.aestronglyMeasurable M_c
            (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hc_bdd x _))
            (integrable_const M_c),
          integral_const, probReal_univ, smul_eq_mul, one_mul, ← finMemBelCost_apply]
      simp_rw [hinner]
      have hm_yonly : Measurable fun y : Fin (k + 1) → Y ↦ wPolicy γ k y u *
          ENNReal.ofReal (finMemBelCost P N (trajBelStateFin P μ₀ N t y (Fin.init u))
            (u (Fin.last k)) + M_c) :=
        (measurable_wPolicy γ k u).mul (hm_belC.comp
          (((measurable_trajBelStateFin P μ₀ N t).comp
            (measurable_id.prodMk measurable_const)).prodMk measurable_const))
      have hfst_open : (openLoopLastKernel P k (μ₀, Fin.init u)).fst =
          (openLoopStateObsKernel P k (μ₀, Fin.init u)).map Prod.snd := by
        rw [openLoopLastKernel_def, Kernel.map_apply _ (by fun_prop), Measure.fst,
          Measure.map_map measurable_fst (by fun_prop)]
        rfl
      rw [hfst_open, lintegral_map hm_yonly measurable_snd]
    simp_rw [hterm]
    let f_bel : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (finMemBelCost P N (trajBelStateFin P μ₀ N t p.2.1
        (Fin.init p.2.2)) (p.2.2 (Fin.last k)) + M_c)
    have hm_initU : Measurable (Fin.init (n := k) (α := fun _ ↦ U)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hm_fbel : Measurable f_bel := hm_belC.comp
      (((measurable_trajBelStateFin P μ₀ N t).comp ((measurable_fst.comp measurable_snd).prodMk
        (hm_initU.comp (measurable_snd.comp measurable_snd)))).prodMk
        ((measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)))
    have hback := (lintegral_pomdpTrajLaw_prefix P μ₀ γ k hm_fbel).symm
    change (∑' u : Fin (k + 1) → U,
        ∫⁻ q, wPolicy γ k q.2 u * f_bel (q.1, q.2, u)
          ∂(openLoopStateObsKernel P k (μ₀, Fin.init u))) = _
    rw [hback]
    let eval_t : (Π _ : Finset.Iic t, BelState X Y U N × U) → BelState X Y U N × U :=
      fun w ↦ w ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    have hm_eval : Measurable eval_t := measurable_pi_apply _
    have hm_evalC : Measurable fun w : Π _ : Finset.Iic t, BelState X Y U N × U ↦
        ENNReal.ofReal (finMemBelCost P N (eval_t w).1 (eval_t w).2 + M_c) :=
      hm_belC.comp hm_eval
    have hm_belPath : Measurable (fun ω : ℕ → X × Y × U ↦
        fun s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)) :=
      measurable_pi_iff.mpr fun s ↦ (measurable_trajBelState P μ₀ N s).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (N + s))))
    have hL_eq : (fun ω : ℕ → X × Y × U ↦ f_bel (fun i ↦ (ω i.1).1,
          fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)) =
        fun ω ↦ ENNReal.ofReal (finMemBelCost P N (eval_t (Preorder.frestrictLe t
          (fun s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)))).1
          (eval_t (Preorder.frestrictLe t
            (fun s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)))).2 + M_c) := by
      ext ω
      dsimp only [f_bel, eval_t, Preorder.frestrictLe_apply]
      rw [trajBelState_def]
      rfl
    rw [hL_eq]
    change ∫⁻ ω, (fun w ↦ ENNReal.ofReal (finMemBelCost P N (eval_t w).1 (eval_t w).2 + M_c))
        ((Preorder.frestrictLe t ∘ fun ω s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)) ω)
        ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) = _
    rw [← lintegral_map hm_evalC
        ((Preorder.measurable_frestrictLe t).comp hm_belPath),
      pomdpTrajLaw_map_belHist_frestrictLe P N μ₀ γInit γ hInit γ_hist hMatch t,
      lintegral_map hm_evalC (Preorder.measurable_frestrictLe t)]
    rfl
  have hint1 : Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω k).1 (ω k).2.2 + M_c)
      (pomdpTrajLaw P (μ₀ : Measure X) γ) :=
    Integrable.of_bound (((P.measurable_c.comp
      ((measurable_fst.comp (measurable_pi_apply k)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k))))).add
      measurable_const).aestronglyMeasurable) (2 * M_c) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hshift_nonneg _ _)]
        linarith [(abs_le.mp (hc_bdd (ω k).1 (ω k).2.2)).2])
  have hint2 : Integrable (fun ω : ℕ → BelState X Y U N × U ↦
      finMemBelCost P N (ω t).1 (ω t).2 + M_c)
      (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist) :=
    Integrable.of_bound (((measurable_finMemBelCost P N hc_bdd).comp (measurable_pi_apply t)).add
      measurable_const).aestronglyMeasurable (2 * M_c) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbel_nonneg _ _)]
        linarith [(abs_le.mp (abs_finMemBelCost_le P N hc_bdd (ω t).1 (ω t).2)).2])
  have hreal := congrArg ENNReal.toReal hl_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ ↦ hshift_nonneg _ _),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ hbel_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hshift_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hbel_nonneg _ _)] at hreal
  have hint1' : Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω k).1 (ω k).2.2)
      (pomdpTrajLaw P (μ₀ : Measure X) γ) :=
    Integrable.of_bound (P.measurable_c.comp ((measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_snd.comp
        (measurable_snd.comp (measurable_pi_apply k))))).aestronglyMeasurable
      M_c (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc_bdd _ _)
  have hint2' : Integrable (fun ω : ℕ → BelState X Y U N × U ↦
      finMemBelCost P N (ω t).1 (ω t).2)
      (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist) :=
    Integrable.of_bound ((measurable_finMemBelCost P N hc_bdd).comp
      (measurable_pi_apply t)).aestronglyMeasurable M_c
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_finMemBelCost_le P N hc_bdd _ _)
  rw [integral_add hint1' (integrable_const M_c), integral_add hint2' (integrable_const M_c),
    integral_const, integral_const, probReal_univ, probReal_univ] at hreal
  linarith

theorem integral_mdpHistValue_eq {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} (hc : Measurable (Function.uncurry c)) {M : ℝ} (hM : ∀ s u, |c s u| ≤ M)
    (η : Kernel (S × U) S) [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    (γ : HistPolicy S U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Measurable (mdpHistValue c η γ β) ∧
      ∫ s₀, mdpHistValue c η γ β s₀ ∂ν₀ =
        ∑' t : ℕ, β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η ν₀ γ) := by
  let κ₀ : Kernel S (Π _ : Finset.Iic 0, S × U) :=
    (Kernel.id ×ₖ ((γ.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop))).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × U)).symm
  let κ_full : Kernel S (ℕ → S × U) := Kernel.traj (mdpHistStepKernel η γ) 0 ∘ₖ κ₀
  have hlaw_eq : ∀ μ : Measure S, IsProbabilityMeasure μ → mdpHistLaw η μ γ = κ_full ∘ₘ μ := by
    intro μ _
    have hm_pi : Measurable
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × U)).symm :=
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × U)).symm.measurable
    rw [mdpHistLaw_def, Kernel.trajMeasure, Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ hm_pi, Measure.comp_assoc]
  have hm_term : ∀ t : ℕ, Measurable fun s₀ : S ↦
      β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) := fun t ↦ by
    have heq : ∀ s₀ : S, ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) =
        ∫ ω, c (ω t).1 (ω t).2 ∂(κ_full s₀) := fun s₀ ↦ by
      rw [hlaw_eq (Measure.dirac s₀) inferInstance, Measure.dirac_bind (Kernel.measurable _)]
    simp_rw [heq]
    exact (hc.comp
      (measurable_pi_apply t)).stronglyMeasurable.integral_kernel.measurable.const_mul (β ^ t)
  have hm_val : Measurable (mdpHistValue c η γ β) := by
    rw [show mdpHistValue c η γ β = fun s₀ ↦ ∑' t : ℕ,
        β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) from
      funext (mdpHistValue_apply c η γ β)]
    exact Measurable.tsum hm_term
  refine ⟨hm_val, ?_⟩
  have hint_t : ∀ t : ℕ, Integrable (fun s₀ : S ↦
      β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ)) ν₀ := fun t ↦
    Integrable.of_bound (hm_term t).aestronglyMeasurable (M * β ^ t) (ae_of_all _ fun s₀ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hM _ _))
        (pow_nonneg hβ₀ t))
  have hsum_norm : Summable fun t : ℕ ↦
      ∫ s₀, ‖β ^ t * ∫ ω, c (ω t).1 (ω t).2
        ∂(mdpHistLaw η (Measure.dirac s₀) γ)‖ ∂ν₀ :=
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_nonneg_of_le
      (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono ((hint_t t).norm) (integrable_const (M * β ^ t)) fun s₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hM _ _))
          (pow_nonneg hβ₀ t)).trans_eq (by simp [mul_comm]))
  rw [show mdpHistValue c η γ β = fun s₀ ↦ ∑' t : ℕ,
      β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) from
    funext (mdpHistValue_apply c η γ β),
    ← integral_tsum_of_summable_integral_norm hint_t hsum_norm]
  refine tsum_congr fun t ↦ ?_
  rw [integral_const_mul]
  congr 1
  have heq : ∀ s₀ : S, ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) =
      ∫ ω, c (ω t).1 (ω t).2 ∂(κ_full s₀) := fun s₀ ↦ by
    rw [hlaw_eq (Measure.dirac s₀) inferInstance, Measure.dirac_bind (Kernel.measurable _)]
  simp_rw [heq]
  rw [hlaw_eq ν₀ inferInstance]
  have hint_c : Integrable (fun ω : ℕ → S × U ↦ c (ω t).1 (ω t).2) (κ_full ∘ₘ ν₀) :=
    Integrable.of_bound (hc.comp (measurable_pi_apply t)).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ hM _ _)
  exact (Measure.integral_bind (Kernel.aemeasurable κ_full) hint_c).symm

theorem pomdpTailValue_eq_integral_mdpHist {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) (γ : AdmissiblePolicy Y U)
    (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk)
    (γ_hist : HistPolicy (BelState X Y U N) U)
    (hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      γ.step (N + t) (y, u) = γ_hist.step t
        (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
          (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
         fun j : Fin t ↦ u ⟨N + j.1, by omega⟩)) :
    pomdpTailValue P N (μ₀ : Measure X) γ =
      ∫ z, mdpHistValue (finMemBelCost P N) (finMemBelKernel P N) γ_hist P.β z
        ∂(initBelLaw P N μ₀ γInit) := by
  rw [pomdpTailValue_def,
    (integral_mdpHistValue_eq (measurable_finMemBelCost P N hc_bdd)
      (abs_finMemBelCost_le P N hc_bdd) (finMemBelKernel P N) (initBelLaw P N μ₀ γInit)
      γ_hist P.hβ_nonneg P.hβ_lt_one).2]
  refine tsum_congr fun t ↦ congrArg (P.β ^ t * ·) ?_
  rw [Nat.add_comm t N]
  exact integral_pomdpTrajLaw_cost_eq P hc_bdd N μ₀ γInit γ hInit γ_hist hMatch t

theorem pomdpTailValue_eq_integral_belPolicyValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N)
    (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat] :
    pomdpTailValue P N (μ₀ : Measure X)
        (admissibleOfInitAndStat P N μ₀ γInit γ_stat) =
      ∫ z, belPolicyValue P N γ_stat z ∂(initBelLaw P N μ₀ γInit) := by
  have hInit := admissibleOfInitAndStat_step_lt P N μ₀ γInit γ_stat
  have hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step (N + t) (y, u) =
        (stationaryHistPolicy γ_stat).step t
          (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
            (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
            (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
           fun j : Fin t ↦ u ⟨N + j.1, by omega⟩) := by
    intro t y u
    rw [admissibleOfInitAndStat_step_add]
    dsimp only [stationaryHistPolicy]
    rw [Kernel.comap_apply]
    congr 1
  rw [pomdpTailValue_eq_integral_mdpHist P hc_bdd N μ₀ γInit
    (admissibleOfInitAndStat P N μ₀ γInit γ_stat) hInit (stationaryHistPolicy γ_stat) hMatch]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  rw [belPolicyValue_def, mdpHistValue_stationaryHistPolicy_eq
    (measurable_finMemBelCost P N hc_bdd) (abs_finMemBelCost_le P N hc_bdd)]

theorem pomdpTailValue_finMem_eq_integral_belPolicyValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] :
    pomdpTailValue P N (μ₀ : Measure X)
        (admissibleOfInitAndFinMem N γInit γN) =
      ∫ z, belPolicyValue P N (γN.comap Prod.snd measurable_snd) z
        ∂(initBelLaw P N μ₀ γInit) := by
  let γ_stat : Kernel (BelState X Y U N) U := γN.comap Prod.snd measurable_snd
  have hInit := admissibleOfInitAndFinMem_step_lt N γInit γN
  have hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      (admissibleOfInitAndFinMem N γInit γN).step (N + t) (y, u) =
        (stationaryHistPolicy γ_stat).step t
          (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
            (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
            (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
           fun j : Fin t ↦ u ⟨N + j.1, by omega⟩) := by
    intro t y u
    rw [admissibleOfInitAndFinMem_step_add]
    dsimp only [stationaryHistPolicy, γ_stat]
    rw [Kernel.comap_apply, Kernel.comap_apply]
    congr 1
    dsimp only
    rw [trajBelStateFin_def]
    rfl
  rw [pomdpTailValue_eq_integral_mdpHist P hc_bdd N μ₀ γInit
    (admissibleOfInitAndFinMem N γInit γN) hInit (stationaryHistPolicy γ_stat) hMatch]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  rw [belPolicyValue_def, mdpHistValue_stationaryHistPolicy_eq
    (measurable_finMemBelCost P N hc_bdd) (abs_finMemBelCost_le P N hc_bdd)]

theorem measurable_belPolicyValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat] :
    Measurable (belPolicyValue P N γ_stat) := by
  rw [show belPolicyValue P N γ_stat =
      mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N) γ_stat P.β from
      funext (belPolicyValue_def P N γ_stat)]
  exact measurable_mdpPolicyValue (measurable_finMemBelCost P N hc_bdd)
    (abs_finMemBelCost_le P N hc_bdd) P.hβ_nonneg P.hβ_lt_one

theorem abs_belPolicyValue_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat]
    (z : BelState X Y U N) : |belPolicyValue P N γ_stat z| ≤ M_c / (1 - P.β) := by
  rw [belPolicyValue_def]
  exact abs_mdpPolicyValue_le (abs_finMemBelCost_le P N hc_bdd) P.hβ_nonneg P.hβ_lt_one z

theorem integrable_belPolicyValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ : Measure (BelState X Y U N)) [IsFiniteMeasure μ]
    (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat] :
    Integrable (belPolicyValue P N γ_stat) μ :=
  Integrable.of_bound (measurable_belPolicyValue P hc_bdd N γ_stat).aestronglyMeasurable
    (M_c / (1 - P.β)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_belPolicyValue_le P hc_bdd N γ_stat z)

theorem measurable_belOptValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    [Countable U] [Nonempty U] (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) : Measurable (belOptValue P N) := by
  rw [show belOptValue P N = mdpOptValue (finMemBelCost P N) (finMemBelKernel P N) P.β from
    funext fun z ↦ (belOptValue_def P N z).trans
      (mdpOptValue_def (finMemBelCost P N) (finMemBelKernel P N) P.β z).symm]
  exact measurable_mdpOptValue (finMemBelCost P N) (finMemBelKernel P N)
    (measurable_finMemBelCost P N hc_bdd) (abs_finMemBelCost_le P N hc_bdd)
    P.hβ_nonneg P.hβ_lt_one

theorem abs_belOptValue_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U] [Nonempty U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (z : BelState X Y U N) : |belOptValue P N z| ≤ M_c / (1 - P.β) := by
  rw [belOptValue_def, ← mdpOptValue_def]
  exact abs_mdpOptValue_le (abs_finMemBelCost_le P N hc_bdd) P.hβ_nonneg P.hβ_lt_one z

theorem integrable_belOptValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    [Countable U] [Nonempty U] (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ : Measure (BelState X Y U N)) [IsFiniteMeasure μ] :
    Integrable (belOptValue P N) μ :=
  Integrable.of_bound (measurable_belOptValue P hc_bdd N).aestronglyMeasurable
    (M_c / (1 - P.β)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_belOptValue_le P hc_bdd N z)

theorem abs_mdpHistValue_bel_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (γ' : HistPolicy (BelState X Y U N) U) (z : BelState X Y U N) :
    |mdpHistValue (finMemBelCost P N) (finMemBelKernel P N) γ' P.β z| ≤ M_c / (1 - P.β) := by
  have hts : Summable fun t : ℕ ↦ P.β ^ t * ∫ ω, finMemBelCost P N (ω t).1 (ω t).2
      ∂(mdpHistLaw (finMemBelKernel P N) (Measure.dirac z) γ') :=
    ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c).of_norm_bounded
      fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦
          abs_finMemBelCost_le P N hc_bdd _ _)) (pow_nonneg P.hβ_nonneg t)
  rw [mdpHistValue_apply, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hts.norm).trans
    ((Summable.tsum_le_tsum (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦
        abs_finMemBelCost_le P N hc_bdd _ _)) (pow_nonneg P.hβ_nonneg t)) hts.norm
      ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c)).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one, div_eq_mul_inv]

theorem integral_belOptValue_le_pomdpTailValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N)
    (γ : AdmissiblePolicy Y U) (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk) :
    ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) ≤ pomdpTailValue P N (μ₀ : Measure X) γ := by
  let γ_hist := belHistPolicyOfAdmissible (X := X) N γ
  have hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      γ.step (N + t) (y, u) = γ_hist.step t
        (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
          (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
         fun j : Fin t ↦ u ⟨N + j.1, by omega⟩) := by
    intro t y u
    dsimp only [γ_hist]
    rw [belHistPolicyOfAdmissible_step, Kernel.comap_apply, histFromBelHist_trajBelStateFin]
  rw [pomdpTailValue_eq_integral_mdpHist P hc_bdd N μ₀ γInit γ hInit γ_hist hMatch]
  have hint_opt : Integrable (belOptValue P N) (initBelLaw P N μ₀ γInit) :=
    integrable_belOptValue P hc_bdd N (initBelLaw P N μ₀ γInit)
  have hm_hist := (integral_mdpHistValue_eq (measurable_finMemBelCost P N hc_bdd)
    (abs_finMemBelCost_le P N hc_bdd) (finMemBelKernel P N) (initBelLaw P N μ₀ γInit)
    γ_hist P.hβ_nonneg P.hβ_lt_one).1
  have hint_hist : Integrable
      (mdpHistValue (finMemBelCost P N) (finMemBelKernel P N) γ_hist P.β)
      (initBelLaw P N μ₀ γInit) :=
    Integrable.of_bound hm_hist.aestronglyMeasurable (M_c / (1 - P.β)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_mdpHistValue_bel_le P hc_bdd N γ_hist z)
  refine integral_mono hint_opt hint_hist fun z ↦ ?_
  rw [belOptValue_def]
  exact ciInf_le ⟨-(M_c / (1 - P.β)), Set.forall_mem_range.mpr fun γ' ↦
    (abs_le.mp (abs_mdpHistValue_bel_le P hc_bdd N γ' z)).1⟩ γ_hist

theorem exists_stationary_delta_opt_belPolicy {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ_stat : Kernel (BelState X Y U N) U, IsMarkovKernel γ_stat ∧
      ∀ z, belPolicyValue P N γ_stat z ≤ belOptValue P N z + ε := by
  by_cases hne : Nonempty (BelState X Y U N)
  · have := hne
    let δ := ε * (1 - P.β)
    have hδ : 0 < δ := mul_pos hε (sub_pos.mpr P.hβ_lt_one)
    obtain ⟨uSel, huSel, hu_bd⟩ := exists_measurable_delta_opt_selector (finMemBelCost P N)
      (finMemBelKernel P N) (measurable_finMemBelCost P N hc_bdd) (abs_finMemBelCost_le P N hc_bdd)
      P.hβ_nonneg P.hβ_lt_one hδ
    let γ_stat : Kernel (BelState X Y U N) U := Kernel.deterministic uSel huSel
    let J := belPolicyValue P N γ_stat
    let V := belOptValue P N
    have hV_eq : V = mdpOptValue (finMemBelCost P N) (finMemBelKernel P N) P.β :=
      funext fun z ↦ (belOptValue_def P N z).trans
        (mdpOptValue_def (finMemBelCost P N) (finMemBelKernel P N) P.β z).symm
    have hJ_eq : J = mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N) γ_stat P.β :=
      funext (belPolicyValue_def P N γ_stat)
    have hJm : Measurable J := measurable_belPolicyValue P hc_bdd N γ_stat
    have hVm : Measurable V := measurable_belOptValue P hc_bdd N
    have hJb : ∀ z, |J z| ≤ M_c / (1 - P.β) := abs_belPolicyValue_le P hc_bdd N γ_stat
    have hVb : ∀ z, |V z| ≤ M_c / (1 - P.β) := abs_belOptValue_le P hc_bdd N
    have hJfp := policyBellmanFun_mdpPolicyValue_eq (η := finMemBelKernel P N) (γ := γ_stat)
      (measurable_finMemBelCost P N hc_bdd) (abs_finMemBelCost_le P N hc_bdd)
      P.hβ_nonneg P.hβ_lt_one
    rw [← hJ_eq] at hJfp
    let D : ℝ := ⨆ z : BelState X Y U N, (J z - V z)
    have hD_bdd : BddAbove (Set.range fun z : BelState X Y U N ↦ J z - V z) :=
      ⟨M_c / (1 - P.β) + M_c / (1 - P.β), Set.forall_mem_range.mpr fun z ↦ by
        linarith [(abs_le.mp (hJb z)).2, (abs_le.mp (hVb z)).1]⟩
    have hDz : ∀ z, J z - V z ≤ δ + P.β * D := fun z ↦ by
      have hJz := congrFun hJfp z
      have hmF : Measurable fun u ↦ finMemBelCost P N z u +
          P.β * ∫ z₁, J z₁ ∂(finMemBelKernel P N (z, u)) :=
        ((measurable_finMemBelCost P N hc_bdd).comp measurable_prodMk_left).add
          ((hJm.stronglyMeasurable.integral_kernel.comp_measurable
            measurable_prodMk_left).measurable.const_mul P.β)
      rw [policyBellmanFun_apply, Kernel.deterministic_apply,
        integral_dirac' _ _ hmF.stronglyMeasurable] at hJz
      have hiJ : Integrable J (finMemBelKernel P N (z, uSel z)) :=
        Integrable.of_bound hJm.aestronglyMeasurable (M_c / (1 - P.β))
          (ae_of_all _ fun z₁ ↦ by simpa [Real.norm_eq_abs] using hJb z₁)
      have hiV : Integrable V (finMemBelKernel P N (z, uSel z)) :=
        Integrable.of_bound hVm.aestronglyMeasurable (M_c / (1 - P.β))
          (ae_of_all _ fun z₁ ↦ by simpa [Real.norm_eq_abs] using hVb z₁)
      have hint : ∫ z₁, (J z₁ - V z₁) ∂(finMemBelKernel P N (z, uSel z)) ≤ D :=
        (integral_mono (hiJ.sub hiV) (integrable_const D) fun z₁ ↦
          le_ciSup hD_bdd z₁).trans_eq (by simp)
      rw [integral_sub hiJ hiV] at hint
      change finMemBelCost P N z (uSel z) +
          P.β * ∫ z₁, J z₁ ∂(finMemBelKernel P N (z, uSel z)) = J z at hJz
      have hu_z := hu_bd z
      rw [← hV_eq] at hu_z
      linarith [mul_le_mul_of_nonneg_left hint P.hβ_nonneg]
    have hD_le : D ≤ ε := by
      have h1 : (1 - P.β) * D ≤ δ := by linarith [ciSup_le hDz]
      have h2 := div_le_div_of_nonneg_right h1 (sub_pos.mpr P.hβ_lt_one).le
      rw [mul_div_cancel_left₀ D (sub_pos.mpr P.hβ_lt_one).ne'] at h2
      simpa [δ, mul_div_cancel_right₀ ε (sub_pos.mpr P.hβ_lt_one).ne'] using h2
    exact ⟨γ_stat, inferInstance, fun z ↦ by linarith [le_ciSup hD_bdd z, hD_le]⟩
  · exact ⟨Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const, inferInstance,
      fun z ↦ (hne ⟨z⟩).elim⟩

end BayesianFilterValueBridge

end Papers.arxiv_2601_00151
