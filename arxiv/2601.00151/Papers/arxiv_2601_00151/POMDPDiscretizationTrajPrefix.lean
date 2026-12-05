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

public import Papers.arxiv_2601_00151.POMDPDiscretizationFilterShift

/-!
# Finite-Prefix POMDP Trajectory Disintegration and Belief Trajectories (Section 4.5 Helper)

Formalizes closed-loop prefix trajectory integration (`lintegral_pomdpTrajLaw_prefix`), the prefix
law correspondence (`pomdpTrajLaw_map_initPrefixLaw`, `pomdpTrajLaw_map_initObsLaw_compProd_step`),
deterministic belief-state trajectories (`trajBelStateFin`, `trajBelState`, `trajBelStateFin_succ`),
and policy embeddings (`belHistPolicyOfAdmissible`, `admissibleOfInitAndStat`,
`admissibleOfInitAndFinMem`) supporting Section 4.5 of `arXiv:2601.00151v1`, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2601.00151».pomdpStepKernel_comp_eq`: one-step `pomdpStepKernel` decomposition.
- `Papers.«arxiv-2601.00151».lintegral_pomdpTrajLaw_prefix`: closed-loop prefix Lebesgue integral
  decomposition over open-loop state-observation kernels.
- `Papers.«arxiv-2601.00151».pomdpTrajLaw_map_initPrefixLaw`,
  `Papers.«arxiv-2601.00151».pomdpTrajLaw_map_initObsLaw_compProd_step`: alignment between
  `pomdpTrajLaw` prefixes and `initPrefixLaw`/`initObsLaw`.
- `Papers.«arxiv-2601.00151».trajBelStateFin`, `Papers.«arxiv-2601.00151».trajBelState`,
  `Papers.«arxiv-2601.00151».trajBelStateFin_succ`: deterministic finite-memory belief trajectories
  and one-step recursion.
- `Papers.«arxiv-2601.00151».belHistPolicyOfAdmissible`,
  `Papers.«arxiv-2601.00151».admissibleOfInitAndStat`,
  `Papers.«arxiv-2601.00151».admissibleOfInitAndFinMem`: policy translations between admissible
  POMDP policies and belief-MDP history/stationary policies.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5.

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

section TrajPrefix

/-- One-step factorization of `pomdpStepKernel P γ n w` through `(P.T _ ⊗ₘ P.O)`. -/
theorem pomdpStepKernel_comp_eq {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (γ : AdmissiblePolicy Y U) (n : ℕ)
    (w : Π _ : Finset.Iic n, X × Y × U) :
    let histFn : (X × Y) → FinMemHistory Y U (n + 1) := fun p ↦
      (Fin.snoc (α := fun _ ↦ Y) (fun i : Fin (n + 1) ↦
        (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1) p.2,
        fun i : Fin (n + 1) ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2)
    let hmeas : Measurable histFn :=
      (measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const
    let κu : Kernel (X × Y) (X × Y × U) :=
      (Kernel.id ×ₖ ((γ.step (n + 1)).comap histFn hmeas)).map fun q ↦ (q.1.1, (q.1.2, q.2))
    pomdpStepKernel P γ n w =
      κu ∘ₘ ((P.T ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1,
        (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2)) ⊗ₘ P.O) := by
  intro histFn hmeas κu
  have hm_out : Measurable fun q : (X × Y) × U ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
  have hnext : (((Kernel.id ×ₖ P.O) ∘ₖ P.T).comap (fun w' : Π _ : Finset.Iic n, X × Y × U ↦
      ((w' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1, (w' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2))
      (by fun_prop)) w =
      (P.T ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1,
        (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2)) ⊗ₘ P.O := by
    rw [Kernel.comap_apply, Kernel.comp_apply, Measure.compProd_eq_comp_prod]
  ext A hA
  rw [pomdpStepKernel_def]
  dsimp only
  rw [Kernel.map_apply _ hm_out, Measure.map_apply hm_out hA, Kernel.compProd_apply (hm_out hA),
    hnext, Measure.bind_apply hA (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
  dsimp only [κu]
  rw [Kernel.map_apply _ hm_out, Measure.map_apply hm_out hA,
    Kernel.id_prod_apply' _ xy (hm_out hA), Kernel.comap_apply, Kernel.comap_apply]

/-- Equivalence splitting `Fin (k + 2) → α` into `Fin.init` and the last coordinate. -/
def finSnocEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) × α ≃ (Fin (k + 2) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun u := (Fin.init u, u (Fin.last (k + 1)))
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (Fin.snoc_last (α := fun _ ↦ α) p.2 p.1)
    simp [Fin.init]
  right_inv u := by
    ext i
    cases i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ ↦ α) (u (Fin.last (k + 1))) (Fin.init u)
    | cast j => simp [Fin.init]

/-- Closed-loop action likelihood weight along observation prefix `y` and action prefix `u`. -/
noncomputable def wPolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) :
    (k : ℕ) → (Fin (k + 1) → Y) → (Fin (k + 1) → U) → ℝ≥0∞
  | 0, y, u => γ.step 0 (y, Fin.elim0) {u 0}
  | k + 1, y, u =>
      wPolicy γ k (Fin.init y) (Fin.init u) *
        γ.step (k + 1) (y, Fin.init u) {u (Fin.last (k + 1))}

@[simp]
theorem wPolicy_zero {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) (y : Fin 1 → Y) (u : Fin 1 → U) :
    wPolicy γ 0 y u = γ.step 0 (y, Fin.elim0) {u 0} := by rfl

@[simp]
theorem wPolicy_succ {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) (k : ℕ) (y : Fin (k + 2) → Y) (u : Fin (k + 2) → U) :
    wPolicy γ (k + 1) y u =
      wPolicy γ k (Fin.init y) (Fin.init u) *
        γ.step (k + 1) (y, Fin.init u) {u (Fin.last (k + 1))} := by rfl

theorem measurable_wPolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass U] (γ : AdmissiblePolicy Y U) (k : ℕ) (u : Fin (k + 1) → U) :
    Measurable fun y : Fin (k + 1) → Y ↦ wPolicy γ k y u := by
  induction k with
  | zero =>
    exact ((γ.step 0).measurable_coe (measurableSet_singleton _)).comp
      (measurable_id.prodMk measurable_const)
  | succ k ih =>
    have hm_init : Measurable (Fin.init (α := fun _ ↦ Y) (n := k + 1)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hm1 := (ih (Fin.init u)).comp hm_init
    have hm2 : Measurable fun y : Fin (k + 2) → Y ↦
        γ.step (k + 1) (y, Fin.init u) {u (Fin.last (k + 1))} :=
      ((γ.step (k + 1)).measurable_coe (measurableSet_singleton (u (Fin.last (k + 1))))).comp
        (measurable_id.prodMk measurable_const)
    exact hm1.mul hm2

/-- Closed-loop finite-prefix Lebesgue integral decomposition over open-loop state-observation
kernels weighted by `wPolicy`. -/
theorem lintegral_pomdpTrajLaw_prefix {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (γ : AdmissiblePolicy Y U) (k : ℕ)
    {f : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)
        ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) =
      ∑' u : Fin (k + 1) → U,
        ∫⁻ q, wPolicy γ k q.2 u * f (q.1, q.2, u)
          ∂(openLoopStateObsKernel P k (μ₀, Fin.init u)) := by
  induction k with
  | zero =>
    let g0 : (Π _ : Finset.Iic 0, X × Y × U) →
        (Fin 1 → X) × (Fin 1 → Y) × (Fin 1 → U) := fun w ↦
      (fun _ ↦ (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1,
       fun _ ↦ (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.1,
       fun _ ↦ (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2)
    have hm_g0 : Measurable g0 := by fun_prop
    have hm_out : Measurable fun q : (X × Y) × U ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
    let initU := (γ.step 0).comap
      (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop)
    have hmap_eq : (pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe 0) =
        ((((μ₀ : Measure X) ⊗ₘ P.O) ⊗ₘ initU).map fun q ↦ (q.1.1, (q.1.2, q.2))).map
          (MeasurableEquiv.piUnique _).symm := by
      rw [pomdpTrajLaw_def]
      dsimp only
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hLHS_eq : (fun ω : ℕ → X × Y × U ↦
          f (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)) =
        fun ω ↦ (f ∘ g0) (Preorder.frestrictLe (π := fun _ ↦ X × Y × U) 0 ω) := by
      funext ω
      simp only [Function.comp_apply, g0, Preorder.frestrictLe_apply]
      refine congrArg f (Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)))
    rw [hLHS_eq, ← lintegral_map (hf.comp hm_g0)
        (Preorder.measurable_frestrictLe (X := fun _ ↦ X × Y × U) 0), hmap_eq,
      lintegral_map (hf.comp hm_g0) (MeasurableEquiv.piUnique _).symm.measurable]
    change ∫⁻ a, ((f ∘ g0) ∘ (MeasurableEquiv.piUnique _).symm) a ∂_ = _
    rw [lintegral_map ((hf.comp hm_g0).comp (MeasurableEquiv.piUnique _).symm.measurable) hm_out]
    have hm_cp : Measurable fun q : (X × Y) × U ↦
        f (fun _ ↦ q.1.1, fun _ ↦ q.1.2, fun _ ↦ q.2) := by
      refine hf.comp ?_; fun_prop
    have h0 : (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0) = default := Subsingleton.elim _ _
    have hcp_fn : (fun a : (X × Y) × U ↦
          ((f ∘ g0) ∘ (MeasurableEquiv.piUnique _).symm) (a.1.1, (a.1.2, a.2))) =
        fun q : (X × Y) × U ↦ f (fun _ ↦ q.1.1, fun _ ↦ q.1.2, fun _ ↦ q.2) := by
      funext q
      simp only [Function.comp_apply, MeasurableEquiv.piUnique_symm_apply, g0, h0,
        uniqueElim_default]
    rw [hcp_fn, Measure.lintegral_compProd hm_cp]
    have hinner : ∀ p : X × Y,
        (∫⁻ v : U, f (fun _ ↦ p.1, fun _ ↦ p.2, fun _ ↦ v) ∂(initU p)) =
          ∑' v : U, γ.step 0 (fun _ ↦ p.2, Fin.elim0) {v} *
            f (fun _ ↦ p.1, fun _ ↦ p.2, fun _ ↦ v) := fun p ↦ by
      rw [lintegral_countable']
      refine tsum_congr fun v ↦ ?_
      dsimp only [initU]
      rw [Kernel.comap_apply, mul_comm]
    simp_rw [hinner]
    have hm_term : ∀ v : U, Measurable fun p : X × Y ↦
        γ.step 0 (fun _ ↦ p.2, Fin.elim0) {v} *
          f (fun _ ↦ p.1, fun _ ↦ p.2, fun _ ↦ v) := fun v ↦
      (((γ.step 0).measurable_coe (measurableSet_singleton v)).comp (by fun_prop)).mul
        (hm_cp.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_tsum fun v ↦ (hm_term v).aemeasurable]
    rw [← (Equiv.funUnique (Fin 1) U).symm.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    have huv : (Equiv.funUnique (Fin 1) U).symm v = fun _ ↦ v := by
      funext i; fin_cases i; simp [Equiv.funUnique]
    let constFn : X × Y → (Fin 1 → X) × (Fin 1 → Y) := fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2)
    have hm_const : Measurable constFn := by fun_prop
    have hprev : openLoopStateObsKernel P 0 (μ₀, Fin.init (fun _ : Fin 1 ↦ v)) =
        ((μ₀ : Measure X) ⊗ₘ P.O).map constFn := by
      rw [openLoopStateObsKernel_zero, Kernel.map_apply _ hm_const]
      congr 1
      ext S hS
      rw [Kernel.comp_apply' _ _ _ hS, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply, Measure.compProd_apply hS]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [Kernel.id_prod_apply' P.O x hS]
    have hm_f0 : Measurable fun p : (Fin 1 → X) × (Fin 1 → Y) ↦
        wPolicy γ 0 p.2 (fun _ : Fin 1 ↦ v) * f (p.1, p.2, fun _ : Fin 1 ↦ v) :=
      ((measurable_wPolicy γ 0 (fun _ : Fin 1 ↦ v)).comp measurable_snd).mul
        (hf.comp ((measurable_fst (α := Fin 1 → X) (β := Fin 1 → Y)).prodMk
          (measurable_snd.prodMk measurable_const)))
    rw [huv, hprev, lintegral_map hm_f0 hm_const]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    simp [wPolicy_zero, constFn]
  | succ k ih =>
    let fSnoc : (Π _ : Finset.Iic k, X × Y × U) × (X × Y × U) →
        Π _ : Finset.Iic (k + 1), X × Y × U := fun p i ↦
      if h : i.1 ≤ k then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hm_snoc : Measurable fSnoc := measurable_pi_iff.mpr fun i ↦ by
      dsimp only [fSnoc]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
    have hf_eq (ω : ℕ → X × Y × U) :
        Preorder.frestrictLe (k + 1) ω = fSnoc (Preorder.frestrictLe k ω, ω (k + 1)) := by
      ext1 ⟨m, hm⟩
      have hm' : m ≤ k + 1 := Finset.mem_Iic.mp hm
      dsimp only [fSnoc, Preorder.frestrictLe_apply]
      split_ifs with hmk
      · rfl
      · have hmk' : m = k + 1 := by omega
        exact congrArg ω hmk'
    have htraj : (pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe (k + 1)) =
        ((pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe k) ⊗ₘ
          pomdpStepKernel P γ k).map fSnoc := by
      rw [pomdpTrajLaw_def]
      dsimp only
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map hm_snoc (by fun_prop), ← pomdpTrajLaw_def]
      exact congrArg (fun fn ↦ Measure.map fn (pomdpTrajLaw P (μ₀ : Measure X) γ))
        (funext hf_eq)
    let g_succ : (Π _ : Finset.Iic (k + 1), X × Y × U) →
        (Fin (k + 2) → X) × (Fin (k + 2) → Y) × (Fin (k + 2) → U) := fun w ↦
      (fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1,
       fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1,
       fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2)
    have hm_g_succ : Measurable g_succ := by fun_prop
    have hm_w : Measurable fun w : (Π _ : Finset.Iic k, X × Y × U) × (X × Y × U) ↦
        f (g_succ (fSnoc w)) := (hf.comp hm_g_succ).comp hm_snoc
    have hLHS_eq : (fun ω : ℕ → X × Y × U ↦
          f (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)) =
        fun ω ↦ (f ∘ g_succ) (Preorder.frestrictLe (π := fun _ ↦ X × Y × U) (k + 1) ω) := rfl
    rw [hLHS_eq, ← lintegral_map (hf.comp hm_g_succ)
        (Preorder.measurable_frestrictLe (X := fun _ ↦ X × Y × U) (k + 1)),
      htraj, lintegral_map (hf.comp hm_g_succ) hm_snoc]
    change ∫⁻ w, ((f ∘ g_succ) ∘ fSnoc) w ∂_ = _
    rw [Measure.lintegral_compProd ((hf.comp hm_g_succ).comp hm_snoc)]
    let g_prev : (Π _ : Finset.Iic k, X × Y × U) →
        (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) := fun w ↦
      (fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1,
       fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1,
       fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2)
    have hg_snoc : ∀ w (z' : X × Y × U), g_succ (fSnoc (w, z')) =
        (Fin.snoc (α := fun _ ↦ X) (g_prev w).1 z'.1,
         Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 z'.2.1,
         Fin.snoc (α := fun _ ↦ U) (g_prev w).2.2 z'.2.2) := fun w z' ↦ by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      all_goals
        cases i using Fin.lastCases with
        | last =>
          simp only [g_succ, fSnoc, Fin.snoc_last, Fin.val_last,
            add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ↓reduceDIte]
        | cast j =>
          have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
          simp [g_succ, g_prev, fSnoc, hj]
    let F_v : U → (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) → ℝ≥0∞ :=
      fun v p ↦ ∫⁻ xy : X × Y,
        γ.step (k + 1) (Fin.snoc (α := fun _ ↦ Y) p.2.1 xy.2, p.2.2) {v} *
          f (Fin.snoc (α := fun _ ↦ X) p.1 xy.1, Fin.snoc (α := fun _ ↦ Y) p.2.1 xy.2,
            Fin.snoc (α := fun _ ↦ U) p.2.2 v)
        ∂(stateObsStepKernel P (p.1 (Fin.last k), p.2.2 (Fin.last k)))
    have hm_Fv : ∀ v : U, Measurable (F_v v) := fun v ↦ by
      have hm_int : Measurable fun q :
          ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U)) × (X × Y) ↦
          γ.step (k + 1) (Fin.snoc (α := fun _ ↦ Y) q.1.2.1 q.2.2, q.1.2.2) {v} *
            f (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2.1 q.2.2,
              Fin.snoc (α := fun _ ↦ U) q.1.2.2 v) := by
        have hm1 : Measurable fun q :
            ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U)) × (X × Y) ↦
            (Fin.snoc (α := fun _ ↦ Y) q.1.2.1 q.2.2, q.1.2.2) :=
          (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
        have hm2 : Measurable fun q :
            ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U)) × (X × Y) ↦
            (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2.1 q.2.2,
              Fin.snoc (α := fun _ ↦ U) q.1.2.2 v) :=
          (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
            ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
              (measurable_fin_snoc (by fun_prop) measurable_const))
        exact (((γ.step (k + 1)).measurable_coe (measurableSet_singleton v)).comp hm1).mul
          (hf.comp hm2)
      exact hm_int.lintegral_kernel_prod_right'
        (κ := (stateObsStepKernel P).comap (fun p ↦ (p.1 (Fin.last k), p.2.2 (Fin.last k)))
          (by fun_prop))
    have hstep_eq : ∀ w : Π _ : Finset.Iic k, X × Y × U,
        (∫⁻ z', f (g_succ (fSnoc (w, z'))) ∂(pomdpStepKernel P γ k w)) =
          ∑' v : U, F_v v (g_prev w) := fun w ↦ by
      rw [pomdpStepKernel_comp_eq]
      let outFn : (X × Y) × U → X × Y × U := fun q ↦ (q.1.1, (q.1.2, q.2))
      have hm_out : Measurable outFn := by fun_prop
      let histFn : X × Y → FinMemHistory Y U (k + 1) := fun p ↦
        (Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 p.2, (g_prev w).2.2)
      have hmeas_h : Measurable histFn :=
        (measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const
      let κu : Kernel (X × Y) (X × Y × U) :=
        (Kernel.id ×ₖ ((γ.step (k + 1)).comap histFn hmeas_h)).map outFn
      have hT_eq : (P.T ((w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1,
          (w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2.2)) ⊗ₘ P.O =
          stateObsStepKernel P ((g_prev w).1 (Fin.last k), (g_prev w).2.2 (Fin.last k)) := by
        rw [stateObsStepKernel_def, Kernel.comp_apply, Measure.compProd_eq_comp_prod]; rfl
      have hbind_eq : κu ∘ₘ ((P.T ((w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1,
          (w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2.2)) ⊗ₘ P.O) =
          κu ∘ₘ (stateObsStepKernel P ((g_prev w).1 (Fin.last k), (g_prev w).2.2 (Fin.last k))) :=
        congrArg (κu ∘ₘ ·) hT_eq
      change ∫⁻ z', f (g_succ (fSnoc (w, z'))) ∂(κu ∘ₘ _) = _
      have hm_zw : Measurable fun z' : X × Y × U ↦ f (g_succ (fSnoc (w, z'))) :=
        (hf.comp hm_g_succ).comp (hm_snoc.comp measurable_prodMk_left)
      rw [hbind_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hm_zw.aemeasurable]
      have hxy : ∀ xy : X × Y, (∫⁻ z', f (g_succ (fSnoc (w, z'))) ∂(κu xy)) =
          ∑' v : U, γ.step (k + 1) (Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 xy.2,
            (g_prev w).2.2) {v} *
              f (Fin.snoc (α := fun _ ↦ X) (g_prev w).1 xy.1,
                Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 xy.2,
                Fin.snoc (α := fun _ ↦ U) (g_prev w).2.2 v) := fun xy ↦ by
        dsimp only [κu]
        rw [Kernel.map_apply _ hm_out, lintegral_map hm_zw hm_out]
        have hprod_xy : (Kernel.id ×ₖ ((γ.step (k + 1)).comap histFn hmeas_h)) xy =
            ((γ.step (k + 1)) (histFn xy)).map (Prod.mk xy) := by
          ext B hB
          rw [Kernel.id_prod_apply' _ xy hB, Kernel.comap_apply,
            Measure.map_apply measurable_prodMk_left hB]
        rw [hprod_xy]
        change ∫⁻ a, ((fun z' ↦ f (g_succ (fSnoc (w, z')))) ∘ outFn) a ∂_ = _
        rw [lintegral_map (hm_zw.comp hm_out) measurable_prodMk_left, lintegral_countable']
        refine tsum_congr fun v ↦ ?_
        dsimp only [Function.comp_apply, histFn, outFn]
        rw [hg_snoc, mul_comm]
      simp_rw [hxy]
      refine lintegral_tsum fun v ↦ ?_
      have hm_v : Measurable fun xy : X × Y ↦
          γ.step (k + 1) (Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 xy.2, (g_prev w).2.2) {v} *
            f (Fin.snoc (α := fun _ ↦ X) (g_prev w).1 xy.1,
              Fin.snoc (α := fun _ ↦ Y) (g_prev w).2.1 xy.2,
              Fin.snoc (α := fun _ ↦ U) (g_prev w).2.2 v) :=
        (((γ.step (k + 1)).measurable_coe (measurableSet_singleton v)).comp
          ((measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const)).mul
          (hf.comp ((measurable_fin_snoc measurable_const measurable_fst).prodMk
            ((measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const)))
      exact hm_v.aemeasurable
    dsimp only [Function.comp_apply]
    simp_rw [hstep_eq]
    rw [show (fun a ↦ ∑' v : U, F_v v (g_prev a)) = fun a ↦ ∑' v : U, (F_v v ∘ g_prev) a from rfl,
      lintegral_tsum fun v ↦ ((hm_Fv v).comp (by fun_prop : Measurable g_prev)).aemeasurable]
    dsimp only [Function.comp_apply]
    have hl_prev : ∀ v : U,
        (∫⁻ w, F_v v (g_prev w)
            ∂((pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe k))) =
          ∑' u_prev : Fin (k + 1) → U,
            ∫⁻ q, wPolicy γ k q.2 u_prev * F_v v (q.1, q.2, u_prev)
              ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev)) := fun v ↦ by
      change ∫⁻ w, (F_v v ∘ g_prev) w ∂_ = _
      rw [lintegral_map ((hm_Fv v).comp (by fun_prop : Measurable g_prev))
        (Preorder.measurable_frestrictLe (X := fun _ ↦ X × Y × U) k)]
      exact ih (hm_Fv v)
    simp_rw [hl_prev]
    rw [← (finSnocEquiv U k).tsum_eq]
    change _ = ∑' p : (Fin (k + 1) → U) × U,
      ∫⁻ q, wPolicy γ (k + 1) q.2 (Fin.snoc (α := fun _ ↦ U) p.1 p.2) *
        f (q.1, q.2, Fin.snoc (α := fun _ ↦ U) p.1 p.2)
        ∂(openLoopStateObsKernel P (k + 1) (μ₀, Fin.init (Fin.snoc (α := fun _ ↦ U) p.1 p.2)))
    rw [tsum_prod']
    conv_rhs => rw [tsum_comm]
    refine tsum_congr fun v ↦ tsum_congr fun u_prev ↦ ?_
    have hinit_u : Fin.init (Fin.snoc (α := fun _ ↦ U) u_prev v) = u_prev :=
      (finSnocEquiv U k).left_inv (u_prev, v) |> congrArg Prod.fst
    rw [hinit_u, openLoopStateObsKernel_succ_eval]
    have hm_snoc_q : Measurable fun q : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
        (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) :=
      (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
        (measurable_fin_snoc (by fun_prop) (by fun_prop))
    have hm_f_u : Measurable fun p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦
        wPolicy γ (k + 1) p.2 (Fin.snoc (α := fun _ ↦ U) u_prev v) *
          f (p.1, p.2, Fin.snoc (α := fun _ ↦ U) u_prev v) :=
      ((measurable_wPolicy γ (k + 1) _).comp measurable_snd).mul
        (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    have hm_cp_q : Measurable fun a : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
        wPolicy γ (k + 1) (Fin.snoc (α := fun _ ↦ X) a.1.1 a.2.1,
          Fin.snoc (α := fun _ ↦ Y) a.1.2 a.2.2).2 (Fin.snoc (α := fun _ ↦ U) u_prev v) *
          f ((Fin.snoc (α := fun _ ↦ X) a.1.1 a.2.1,
            Fin.snoc (α := fun _ ↦ Y) a.1.2 a.2.2).1,
            (Fin.snoc (α := fun _ ↦ X) a.1.1 a.2.1,
              Fin.snoc (α := fun _ ↦ Y) a.1.2 a.2.2).2,
            Fin.snoc (α := fun _ ↦ U) u_prev v) := hm_f_u.comp hm_snoc_q
    rw [lintegral_map hm_f_u hm_snoc_q, Measure.lintegral_compProd hm_cp_q]
    refine lintegral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only [F_v]
    rw [Kernel.comap_apply]
    have hm_integrand : Measurable fun xy : X × Y ↦
        γ.step (k + 1) (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2, u_prev) {v} *
          f (Fin.snoc (α := fun _ ↦ X) q.1 xy.1, Fin.snoc (α := fun _ ↦ Y) q.2 xy.2,
            Fin.snoc (α := fun _ ↦ U) u_prev v) :=
      (((γ.step (k + 1)).measurable_coe (measurableSet_singleton v)).comp
        ((measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const)).mul
        (hf.comp ((measurable_fin_snoc measurable_const measurable_fst).prodMk
          ((measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const)))
    rw [← lintegral_const_mul _ hm_integrand]
    refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
    have hinit_y : Fin.init (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2) = q.2 :=
      (finSnocEquiv Y k).left_inv (q.2, xy.2) |> congrArg Prod.fst
    have hlast_u : (Fin.snoc (α := fun _ ↦ U) u_prev v) (Fin.last (k + 1)) = v :=
      Fin.snoc_last (α := fun _ ↦ U) v u_prev
    dsimp only
    rw [wPolicy_succ, hinit_y, hinit_u, hlast_u, mul_assoc]

/-- Trajectory prefix tuple `(X_{[0,k]}, Y_{[0,k]}, U_{[0,k-1]})` extracted from `ω`. -/
def trajPrefixTuple {X Y U : Type*} (k : ℕ) (ω : ℕ → X × Y × U) :
    (Fin (k + 1) → X) × FinMemHistory Y U k :=
  (fun i ↦ (ω i.1).1, (fun i ↦ (ω i.1).2.1, fun j ↦ (ω j.1).2.2))

theorem trajPrefixTuple_def {X Y U : Type*} (k : ℕ) (ω : ℕ → X × Y × U) :
    trajPrefixTuple k ω =
      (fun i ↦ (ω i.1).1, (fun i ↦ (ω i.1).2.1, fun j ↦ (ω j.1).2.2)) := by rfl

theorem measurable_trajPrefixTuple {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (k : ℕ) :
    Measurable (trajPrefixTuple (X := X) (Y := Y) (U := U) k) := by
  refine (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
    ((measurable_pi_iff.mpr fun i ↦
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i.1))).prodMk
      (measurable_pi_iff.mpr fun j ↦
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j.1))))

/-- Prefix trajectory laws under `pomdpTrajLaw` agree with `initPrefixLaw` on `k ≤ N`. -/
theorem pomdpTrajLaw_map_initPrefixLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) (γ : AdmissiblePolicy Y U)
    (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk) (k : ℕ) (hk : k ≤ N) :
    (pomdpTrajLaw P (μ₀ : Measure X) γ).map (trajPrefixTuple k) =
        initPrefixLaw P N μ₀ γInit k hk ∧
      (pomdpTrajLaw P (μ₀ : Measure X) γ).map (fun ω ↦ (trajPrefixTuple k ω, (ω k).2.2)) =
        initPrefixLaw P N μ₀ γInit k hk ⊗ₘ ((γ.step k).comap Prod.snd measurable_snd) := by
  induction k with
  | zero =>
    let f0 : ((X × Y) × U) → ((Fin 1 → X) × FinMemHistory Y U 0) × U := fun q ↦
      ((fun _ ↦ q.1.1, (fun _ ↦ q.1.2, Fin.elim0)), q.2)
    have hm_f0 : Measurable f0 := by fun_prop
    have hmap0 : (pomdpTrajLaw P (μ₀ : Measure X) γ).map
        (fun ω ↦ (trajPrefixTuple 0 ω, (ω 0).2.2)) =
        (((μ₀ : Measure X) ⊗ₘ P.O) ⊗ₘ
          ((γ.step 0).comap (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0))
            (by fun_prop))).map f0 := by
      rw [pomdpTrajLaw_def]
      dsimp only
      let e0 : (Π _ : Finset.Iic 0, X × Y × U) → ((Fin 1 → X) × FinMemHistory Y U 0) × U :=
        fun w ↦ ((fun _ ↦ (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1,
          (fun _ ↦ (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.1, Fin.elim0)),
          (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2)
      have hm_e0 : Measurable e0 := by fun_prop
      have heq : (fun ω : ℕ → X × Y × U ↦ (trajPrefixTuple 0 ω, (ω 0).2.2)) =
          e0 ∘ Preorder.frestrictLe (π := fun _ ↦ X × Y × U) 0 := by
        funext ω
        refine Prod.ext (Prod.ext (funext fun i ↦ by fin_cases i; rfl)
          (Prod.ext (funext fun i ↦ by fin_cases i; rfl)
            (funext fun j ↦ Fin.elim0 j))) rfl
      rw [heq, ← Measure.map_map hm_e0
          (Preorder.measurable_frestrictLe (X := fun _ ↦ X × Y × U) 0),
        Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe (X := fun _ ↦ X × Y × U) 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map hm_e0 (by fun_prop),
        Measure.map_map (hm_e0.comp (MeasurableEquiv.piUnique _).symm.measurable) (by fun_prop)]
      rfl
    have hcomp0 : (((μ₀ : Measure X) ⊗ₘ P.O) ⊗ₘ
        ((γ.step 0).comap (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop))).map
          f0 =
        initPrefixLaw P N μ₀ γInit 0 hk ⊗ₘ ((γ.step 0).comap Prod.snd measurable_snd) := by
      ext B hB
      rw [initPrefixLaw_zero, Measure.map_apply hm_f0 hB, Measure.compProd_apply (hm_f0 hB),
        Measure.compProd_apply hB,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hB) (by fun_prop)]
      refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [f0]
      rw [Kernel.comap_apply, Kernel.comap_apply]
      rfl
    rw [hmap0, hcomp0]
    refine ⟨?_, rfl⟩
    have hfst_map : (pomdpTrajLaw P (μ₀ : Measure X) γ).map (trajPrefixTuple 0) =
        ((pomdpTrajLaw P (μ₀ : Measure X) γ).map
          (fun ω ↦ (trajPrefixTuple 0 ω, (ω 0).2.2))).map Prod.fst :=
      (Measure.map_map measurable_fst ((measurable_trajPrefixTuple 0).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 0))))).symm
    rw [hfst_map, hmap0, hcomp0, ← Measure.fst, Measure.fst_compProd]
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have hk_le : k ≤ N := hk_lt.le
    obtain ⟨_, ih_u⟩ := ih hk_le
    rw [hInit k hk_lt] at ih_u
    let stepXY := (stateObsStepKernel P).comap
      (fun p : ((Fin (k + 1) → X) × FinMemHistory Y U k) × U ↦ (p.1.1 (Fin.last k), p.2))
      (by fun_prop)
    let f_next : (((Fin (k + 1) → X) × FinMemHistory Y U k) × U) × (X × Y) →
        (Fin (k + 2) → X) × FinMemHistory Y U (k + 1) := fun q ↦
      (Fin.snoc (α := fun _ ↦ X) q.1.1.1 q.2.1,
       (Fin.snoc (α := fun _ ↦ Y) q.1.1.2.1 q.2.2, Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2))
    have hm_fnext : Measurable f_next :=
      (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
        ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
          (measurable_fin_snoc (by fun_prop) (by fun_prop)))
    have hm_trajStep : Measurable fun ω : ℕ → X × Y × U ↦
        ((trajPrefixTuple k ω, (ω k).2.2), ((ω (k + 1)).1, (ω (k + 1)).2.1), (ω (k + 1)).2.2) :=
      ((measurable_trajPrefixTuple k).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k)))).prodMk
        (((measurable_fst.comp (measurable_pi_apply (k + 1))).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (k + 1))))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (k + 1)))))
    have htraj_step : (pomdpTrajLaw P (μ₀ : Measure X) γ).map
        (fun ω ↦ ((trajPrefixTuple k ω, (ω k).2.2), ((ω (k + 1)).1, (ω (k + 1)).2.1),
          (ω (k + 1)).2.2)) =
        (initPrefixLaw P N μ₀ γInit k hk_le ⊗ₘ
            ((γInit.step k hk_lt).comap Prod.snd measurable_snd)) ⊗ₘ
          (((stateObsStepKernel P).comap
            (fun p : ((Fin (k + 1) → X) × FinMemHistory Y U k) × U ↦ (p.1.1 (Fin.last k), p.2))
            (by fun_prop)) ⊗ₖ
            ((γ.step (k + 1)).comap
              (fun q : (((Fin (k + 1) → X) × FinMemHistory Y U k) × U) × (X × Y) ↦
                (Fin.snoc (α := fun _ ↦ Y) q.1.1.2.1 q.2.2,
                  Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2))
              ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
                (measurable_fin_snoc (by fun_prop) (by fun_prop))))) := by
      let mapW : (Π _ : Finset.Iic k, X × Y × U) →
          ((Fin (k + 1) → X) × FinMemHistory Y U k) × U := fun w ↦
        ((fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1,
          (fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1,
           fun j ↦ (w ⟨j.1, Finset.mem_Iic.mpr j.2.le⟩).2.2)),
         (w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2.2)
      let assocXYU : X × Y × U → (X × Y) × U := fun z ↦ ((z.1, z.2.1), z.2.2)
      have hm_mapW : Measurable mapW := by fun_prop
      have hm_assoc : Measurable assocXYU := by fun_prop
      have hmap_W : ((pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe k)).map mapW =
          initPrefixLaw P N μ₀ γInit k hk_le ⊗ₘ
            ((γInit.step k hk_lt).comap Prod.snd measurable_snd) := by
        rw [Measure.map_map hm_mapW (Preorder.measurable_frestrictLe k)]
        exact ih_u
      have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := k)
        (X := fun _ : ℕ ↦ X × Y × U)
        (μ₀ := (((μ₀ : Measure X) ⊗ₘ P.O) ⊗ₘ
          ((γ.step 0).comap (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop))).map
          fun q ↦ (q.1.1, (q.1.2, q.2)))
        (κ := pomdpStepKernel P γ)
      rw [← pomdpTrajLaw_def] at hpair
      have hLHS_fn : (fun ω : ℕ → X × Y × U ↦
            ((trajPrefixTuple k ω, (ω k).2.2), ((ω (k + 1)).1, (ω (k + 1)).2.1),
              (ω (k + 1)).2.2)) =
          Prod.map mapW assocXYU ∘ fun a ↦ (Preorder.frestrictLe k a, a (k + 1)) := rfl
      rw [hLHS_fn, ← Measure.map_map (hm_mapW.prodMap hm_assoc) (by fun_prop), ← hpair]
      ext B hB
      rw [Measure.map_apply (hm_mapW.prodMap hm_assoc) hB,
        Measure.compProd_apply ((hm_mapW.prodMap hm_assoc) hB),
        Measure.compProd_apply hB, ← hmap_W,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hm_mapW]
      refine lintegral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      have hpre : Prod.mk w ⁻¹' (Prod.map mapW assocXYU ⁻¹' B) =
          assocXYU ⁻¹' (Prod.mk (mapW w) ⁻¹' B) := rfl
      rw [hpre, ← Measure.map_apply hm_assoc (measurable_prodMk_left hB),
        pomdpStepKernel_def, Kernel.map_apply _ (by fun_prop),
        Measure.map_map hm_assoc (by fun_prop),
        show assocXYU ∘ (fun q : (X × Y) × U ↦ (q.1.1, (q.1.2, q.2))) = id from rfl,
        Measure.map_id, Kernel.compProd_apply (measurable_prodMk_left hB),
        Kernel.compProd_apply (measurable_prodMk_left hB), Kernel.comap_apply,
        Kernel.comap_apply, stateObsStepKernel_def]
      refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
      dsimp only [Kernel.comap_apply, mapW]
      congr 2
      refine Prod.ext rfl (funext fun i ↦ ?_)
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp
    have hmap1 : (pomdpTrajLaw P (μ₀ : Measure X) γ).map (trajPrefixTuple (k + 1)) =
        initPrefixLaw P N μ₀ γInit (k + 1) hk := by
      let proj1 : (((Fin (k + 1) → X) × FinMemHistory Y U k) × U) × ((X × Y) × U) →
          (Fin (k + 2) → X) × FinMemHistory Y U (k + 1) :=
        fun r ↦ f_next (r.1, r.2.1)
      have hm_proj1 : Measurable proj1 :=
        hm_fnext.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have heq1 : (trajPrefixTuple (k + 1) (X := X) (Y := Y) (U := U)) = proj1 ∘
          fun ω ↦ ((trajPrefixTuple k ω, (ω k).2.2), ((ω (k + 1)).1, (ω (k + 1)).2.1),
            (ω (k + 1)).2.2) := by
        funext ω
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
        · cases i using Fin.lastCases with
          | last =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_last (α := fun _ ↦ X)]; rfl
          | cast j =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_castSucc (α := fun _ ↦ X)]; rfl
        · cases i using Fin.lastCases with
          | last =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_last (α := fun _ ↦ Y)]; rfl
          | cast j' =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_castSucc (α := fun _ ↦ Y)]; rfl
        · cases j using Fin.lastCases with
          | last =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_last (α := fun _ ↦ U)]; rfl
          | cast j' =>
            dsimp only [Function.comp_apply, trajPrefixTuple, proj1, f_next]
            rw [Fin.snoc_castSucc (α := fun _ ↦ U)]; rfl
      rw [heq1, ← Measure.map_map hm_proj1 hm_trajStep, htraj_step, initPrefixLaw_succ]
      ext A hA
      rw [Measure.map_apply hm_proj1 hA, Measure.map_apply hm_fnext hA,
        Measure.compProd_apply (hm_proj1 hA), Measure.compProd_apply (hm_fnext hA)]
      refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [proj1]
      rw [Kernel.compProd_apply (measurable_prodMk_left (hm_proj1 hA))]
      have hset : ∀ xy : X × Y,
          ((γ.step (k + 1)).comap
            (fun q : (((Fin (k + 1) → X) × FinMemHistory Y U k) × U) × (X × Y) ↦
              (Fin.snoc (α := fun _ ↦ Y) q.1.1.2.1 q.2.2,
                Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2))
            ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
              (measurable_fin_snoc (by fun_prop) (by fun_prop)))) (p, xy)
            (Prod.mk xy ⁻¹' (Prod.mk p ⁻¹' (proj1 ⁻¹' A))) =
          (Prod.mk p ⁻¹' (f_next ⁻¹' A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) xy := fun xy ↦ by
        by_cases hxy : f_next (p, xy) ∈ A
        · have hpre : Prod.mk xy ⁻¹' (Prod.mk p ⁻¹' (proj1 ⁻¹' A)) = Set.univ := by
            ext u; simpa [proj1] using hxy
          rw [hpre, measure_univ]
          exact (Set.indicator_of_mem (f := fun _ ↦ (1 : ℝ≥0∞)) hxy).symm
        · have hpre : Prod.mk xy ⁻¹' (Prod.mk p ⁻¹' (proj1 ⁻¹' A)) = ∅ := by
            ext u; simpa [proj1] using hxy
          rw [hpre, measure_empty]
          exact (Set.indicator_of_notMem (f := fun _ ↦ (1 : ℝ≥0∞)) hxy).symm
      rw [← lintegral_indicator_one (measurable_prodMk_left (hm_fnext hA))]
      refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
      exact hset xy
    refine ⟨hmap1, ?_⟩
    let proj2 : (((Fin (k + 1) → X) × FinMemHistory Y U k) × U) × ((X × Y) × U) →
        ((Fin (k + 2) → X) × FinMemHistory Y U (k + 1)) × U :=
      fun r ↦ (f_next (r.1, r.2.1), r.2.2)
    have hm_proj2 : Measurable proj2 :=
      (hm_fnext.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have heq2 : (fun ω : ℕ → X × Y × U ↦ (trajPrefixTuple (k + 1) ω, (ω (k + 1)).2.2)) =
        proj2 ∘ fun ω ↦ ((trajPrefixTuple k ω, (ω k).2.2), ((ω (k + 1)).1, (ω (k + 1)).2.1),
          (ω (k + 1)).2.2) := by
      funext ω
      refine Prod.ext (Prod.ext (funext fun i ↦ ?_)
        (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))) rfl
      · cases i using Fin.lastCases with
        | last =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_last (α := fun _ ↦ X)]; rfl
        | cast j =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_castSucc (α := fun _ ↦ X)]; rfl
      · cases i using Fin.lastCases with
        | last =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_last (α := fun _ ↦ Y)]; rfl
        | cast j' =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_castSucc (α := fun _ ↦ Y)]; rfl
      · cases j using Fin.lastCases with
        | last =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_last (α := fun _ ↦ U)]; rfl
        | cast j' =>
          dsimp only [Function.comp_apply, trajPrefixTuple, proj2, f_next]
          rw [Fin.snoc_castSucc (α := fun _ ↦ U)]; rfl
    rw [heq2, ← Measure.map_map hm_proj2 hm_trajStep, htraj_step, initPrefixLaw_succ]
    ext B hB
    rw [Measure.map_apply hm_proj2 hB, Measure.compProd_apply (hm_proj2 hB),
      Measure.compProd_apply hB,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hm_fnext]
    change _ = ∫⁻ a, ((fun q ↦
      ((γ.step (k + 1)).comap Prod.snd (by fun_prop) q) (Prod.mk q ⁻¹' B)) ∘ f_next) a ∂_
    rw [Measure.lintegral_compProd ((Kernel.measurable_kernel_prodMk_left hB).comp hm_fnext)]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [proj2]
    rw [Kernel.compProd_apply (measurable_prodMk_left (hm_proj2 hB))]
    refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
    dsimp only [Kernel.comap_apply]
    rfl

/-- Observation-action prefix `(Y_{[0, k]}, U_{[0, k-1]})` extracted from trajectory `ω`. -/
def trajHist {X Y U : Type*} (ω : ℕ → X × Y × U) (k : ℕ) : FinMemHistory Y U k :=
  (fun i ↦ (ω i.1).2.1, fun j ↦ (ω j.1).2.2)

theorem trajHist_def {X Y U : Type*} (ω : ℕ → X × Y × U) (k : ℕ) :
    trajHist ω k = (fun i ↦ (ω i.1).2.1, fun j ↦ (ω j.1).2.2) := by rfl

theorem measurable_trajHist {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (k : ℕ) : Measurable (fun ω : ℕ → X × Y × U ↦ trajHist ω k) :=
  (measurable_pi_iff.mpr fun i ↦
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i.1))).prodMk
    (measurable_pi_iff.mpr fun j ↦
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j.1)))

/-- Distribution of `(trajHist ω N, (ω N).2.2)` under `pomdpTrajLaw` agrees with
`initObsLaw P N μ₀ γInit ⊗ₘ γ.step N`. -/
theorem pomdpTrajLaw_map_initObsLaw_compProd_step {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) (γ : AdmissiblePolicy Y U)
    (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk) :
    (pomdpTrajLaw P (μ₀ : Measure X) γ).map (fun ω ↦ (trajHist ω N, (ω N).2.2)) =
      (initObsLaw P N μ₀ γInit) ⊗ₘ (γ.step N) := by
  have hm_pair : Measurable fun ω : ℕ → X × Y × U ↦ (trajPrefixTuple N ω, (ω N).2.2) :=
    (measurable_trajPrefixTuple N).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))
  have hcomp : (fun ω : ℕ → X × Y × U ↦ (trajHist ω N, (ω N).2.2)) =
      Prod.map Prod.snd id ∘ fun ω ↦ (trajPrefixTuple N ω, (ω N).2.2) := rfl
  rw [hcomp, ← Measure.map_map (measurable_snd.prodMap measurable_id) hm_pair,
    (pomdpTrajLaw_map_initPrefixLaw P N μ₀ γInit γ hInit N le_rfl).2]
  ext B hB
  rw [Measure.map_apply (measurable_snd.prodMap measurable_id) hB,
    Measure.compProd_apply ((measurable_snd.prodMap measurable_id) hB),
    Measure.compProd_apply hB, initObsLaw_def,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) measurable_snd]
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply]
  rfl

/-- Deterministic construction of the finite-memory belief state at time `t` from finite history
`(y, u) : Fin (N + t + 1) → Y × Fin (N + t) → U`. -/
noncomputable def trajBelStateFin {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ)
    (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U) : BelState X Y U N :=
  (fwdPriorFin P μ₀ t (Nat.le_add_left t N) y u,
   (fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩,
    fun j : Fin N ↦ u ⟨t + j.1, by omega⟩))

theorem trajBelStateFin_def {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ)
    (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U) :
    trajBelStateFin P μ₀ N t y u =
      (fwdPriorFin P μ₀ t (Nat.le_add_left t N) y u,
       (fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩,
        fun j : Fin N ↦ u ⟨t + j.1, by omega⟩)) := by rfl

theorem measurable_trajBelStateFin {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ) :
    Measurable (fun h : FinMemHistory Y U (N + t) ↦ trajBelStateFin P μ₀ N t h.1 h.2) :=
  (measurable_fwdPriorFin P μ₀ t (N + t) (Nat.le_add_left t N)).prodMk
    ((measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (⟨t + i.1, by omega⟩ : Fin (N + t + 1))).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (⟨t + j.1, by omega⟩ : Fin (N + t))).comp measurable_snd))

/-- Belief-MDP state `Z_t` along a POMDP trajectory `ω : ℕ → X × Y × U`. -/
noncomputable def trajBelState {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ)
    (ω : ℕ → X × Y × U) : BelState X Y U N :=
  trajBelStateFin P μ₀ N t (fun i ↦ (ω i.1).2.1) (fun j ↦ (ω j.1).2.2)

theorem trajBelState_def {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ) (ω : ℕ → X × Y × U) :
    trajBelState P μ₀ N t ω =
      trajBelStateFin P μ₀ N t (fun i ↦ (ω i.1).2.1) (fun j ↦ (ω j.1).2.2) := by rfl

theorem measurable_trajBelState {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ) :
    Measurable (trajBelState P μ₀ N t) :=
  (measurable_trajBelStateFin P μ₀ N t).comp (measurable_trajHist (N + t))

/-- One-step recursion relating `trajBelStateFin` at `t + 1` to `nextBelState`. -/
theorem trajBelStateFin_succ {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ)
    (y_prev : Fin (N + t + 1) → Y) (u_prev : Fin (N + t) → U) (y' : Y) (u' : U) :
    trajBelStateFin P μ₀ N (t + 1) (Fin.snoc (α := fun _ ↦ Y) y_prev y')
        (Fin.snoc (α := fun _ ↦ U) u_prev u') =
      nextBelState P N (trajBelStateFin P μ₀ N t y_prev u_prev) u' y' := by
  rw [nextBelState_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [trajBelStateFin]
    rw [fwdPriorFin_succ]
    have hpr : fwdPriorFin P μ₀ t (Nat.le_of_succ_le (Nat.le_add_left (t + 1) N))
          (Fin.snoc (α := fun _ ↦ Y) y_prev y') (Fin.snoc (α := fun _ ↦ U) u_prev u') =
        fwdPriorFin P μ₀ t (Nat.le_add_left t N) y_prev u_prev :=
      fwdPriorFin_prefix P μ₀ t (N + (t + 1)) (N + t) _ _ _ _ _ _
        (fun k hk₁ hk₂ _ ↦ by
          change Fin.snoc (α := fun _ ↦ Y) y_prev y' ⟨k, hk₁⟩ = y_prev ⟨k, hk₂⟩
          have hidx : (⟨k, hk₁⟩ : Fin (N + (t + 1) + 1)) =
              (⟨k, hk₂⟩ : Fin (N + t + 1)).castSucc := Fin.ext rfl
          rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ Y) y' y_prev ⟨k, hk₂⟩])
        (fun k hk₁ hk₂ _ ↦ by
          change Fin.snoc (α := fun _ ↦ U) u_prev u' ⟨k, hk₁⟩ = u_prev ⟨k, hk₂⟩
          have hidx : (⟨k, hk₁⟩ : Fin (N + (t + 1))) =
              (⟨k, hk₂⟩ : Fin (N + t)).castSucc := Fin.ext rfl
          rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ U) u' u_prev ⟨k, hk₂⟩])
    have hy_eq : (Fin.snoc (α := fun _ ↦ Y) y_prev y') ⟨t, by omega⟩ =
        y_prev ⟨t + 0, by omega⟩ := by
      have hidx : (⟨t, by omega⟩ : Fin (N + (t + 1) + 1)) =
          (⟨t, by omega⟩ : Fin (N + t + 1)).castSucc := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ Y) y' y_prev]
      exact congrArg y_prev (Fin.ext (by simp))
    have hu_eq : (Fin.snoc (α := fun _ ↦ U) u_prev u') ⟨t, by omega⟩ =
        (Fin.snoc (α := fun _ ↦ U) (fun j : Fin N ↦ u_prev ⟨t + j.1, by omega⟩) u') 0 := by
      by_cases hN : N = 0
      · subst hN
        have h1 : (⟨t, by omega⟩ : Fin (0 + (t + 1))) = Fin.last (0 + t) := Fin.ext (by simp)
        have h0 : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
        rw [h1, h0, Fin.snoc_last (α := fun _ ↦ U) u' u_prev,
          Fin.snoc_last (α := fun _ ↦ U) u']
      · have hlt : t < N + t := by omega
        have h1 : (⟨t, by omega⟩ : Fin (N + (t + 1))) =
            (⟨t, hlt⟩ : Fin (N + t)).castSucc := Fin.ext rfl
        have h0 : (0 : Fin (N + 1)) = (⟨0, Nat.pos_of_ne_zero hN⟩ : Fin N).castSucc :=
          Fin.ext rfl
        rw [h1, h0, Fin.snoc_castSucc (α := fun _ ↦ U) u' u_prev,
          Fin.snoc_castSucc (α := fun _ ↦ U) u']
        exact congrArg u_prev (Fin.ext (by simp))
    rw [hpr, hy_eq, hu_eq]
    simp only [Fin.val_zero]
  · refine funext fun i ↦ ?_
    dsimp only [trajBelStateFin]
    rw [shiftHistory_def]
    cases i using Fin.lastCases with
    | last =>
      dsimp only [Fin.tail]
      rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ Y) y']
      have hidx : (⟨t + 1 + (Fin.last N).1, by omega⟩ : Fin (N + (t + 1) + 1)) =
          Fin.last (N + t + 1) := Fin.ext (by simp; omega)
      rw [hidx, Fin.snoc_last (α := fun _ ↦ Y) y' y_prev]
    | cast j =>
      dsimp only [Fin.tail]
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc (α := fun _ ↦ Y) y']
      have hidx : (⟨t + 1 + j.castSucc.1, by omega⟩ : Fin (N + (t + 1) + 1)) =
          (⟨t + j.succ.1, by omega⟩ : Fin (N + t + 1)).castSucc := Fin.ext (by simp; omega)
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ Y) y' y_prev]
  · refine funext fun j ↦ ?_
    dsimp only [trajBelStateFin]
    rw [shiftHistory_def]
    have hj_lt : j.1 + 1 ≤ N := j.2
    by_cases hlast : j.1 + 1 = N
    · have hj_last : j.succ = Fin.last N := Fin.ext (by simp [hlast])
      dsimp only [Fin.tail]
      rw [hj_last, Fin.snoc_last (α := fun _ ↦ U) u']
      have hidx : (⟨t + 1 + j.1, by omega⟩ : Fin (N + (t + 1))) = Fin.last (N + t) :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.snoc_last (α := fun _ ↦ U) u' u_prev]
    · have hj_cast : j.succ = (⟨j.1 + 1, by omega⟩ : Fin N).castSucc := Fin.ext rfl
      dsimp only [Fin.tail]
      rw [hj_cast, Fin.snoc_castSucc (α := fun _ ↦ U) u']
      have hidx : (⟨t + 1 + j.1, by omega⟩ : Fin (N + (t + 1))) =
          (⟨t + (j.1 + 1), by omega⟩ : Fin (N + t)).castSucc := Fin.ext (by simp; omega)
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ U) u' u_prev]

/-- Reconstruct observation-action history `(y_{[0,N+t]}, u_{[0,N+t-1]})` from a belief-MDP
history `(z_{[0,t]}, u_{[N,N+t-1]})`. -/
def histFromBelHist {X Y U : Type*} [MeasurableSpace X] (N t : ℕ)
    (p : (Fin (t + 1) → BelState X Y U N) × (Fin t → U)) : FinMemHistory Y U (N + t) :=
  (fun i : Fin (N + t + 1) ↦
    if h : i.1 ≤ N then (p.1 0).2.1 ⟨i.1, Nat.lt_succ_of_le h⟩
    else (p.1 ⟨i.1 - N, by omega⟩).2.1 (Fin.last N),
   fun j : Fin (N + t) ↦
    if h : j.1 < N then (p.1 0).2.2 ⟨j.1, h⟩
    else p.2 ⟨j.1 - N, by omega⟩)

theorem histFromBelHist_def {X Y U : Type*} [MeasurableSpace X] (N t : ℕ)
    (p : (Fin (t + 1) → BelState X Y U N) × (Fin t → U)) :
    histFromBelHist N t p =
      (fun i : Fin (N + t + 1) ↦
        if h : i.1 ≤ N then (p.1 0).2.1 ⟨i.1, Nat.lt_succ_of_le h⟩
        else (p.1 ⟨i.1 - N, by omega⟩).2.1 (Fin.last N),
       fun j : Fin (N + t) ↦
        if h : j.1 < N then (p.1 0).2.2 ⟨j.1, h⟩
        else p.2 ⟨j.1 - N, by omega⟩) := by rfl

theorem measurable_histFromBelHist {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (N t : ℕ) :
    Measurable (histFromBelHist (X := X) (Y := Y) (U := U) N t) := by
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  · by_cases h : i.1 ≤ N
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp
        ((measurable_pi_apply 0).comp measurable_fst)))
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp
        ((measurable_pi_apply _).comp measurable_fst)))
  · by_cases h : j.1 < N
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply 0).comp measurable_fst)))
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd

/-- Left-inverse identity showing `histFromBelHist` recovers `(y, u)` from `trajBelStateFin`. -/
theorem histFromBelHist_trajBelStateFin {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (N t : ℕ)
    (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U) :
    histFromBelHist N t
        (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
          (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
         fun j : Fin t ↦ u ⟨N + j.1, by omega⟩) =
      (y, u) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only [histFromBelHist, trajBelStateFin]
    split_ifs with h
    · exact congrArg y (Fin.ext (by simp))
    · exact congrArg y (Fin.ext (by simp; omega))
  · dsimp only [histFromBelHist, trajBelStateFin]
    split_ifs with h
    · exact congrArg u (Fin.ext (by simp))
    · exact congrArg u (Fin.ext (by simp; omega))

/-- Pull back an admissible POMDP policy `γ` to a history-dependent belief-MDP policy. -/
noncomputable def belHistPolicyOfAdmissible {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (N : ℕ) (γ : AdmissiblePolicy Y U) :
    HistPolicy (BelState X Y U N) U where
  step t := (γ.step (N + t)).comap (histFromBelHist N t) (measurable_histFromBelHist N t)

theorem belHistPolicyOfAdmissible_step {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (N : ℕ) (γ : AdmissiblePolicy Y U) (t : ℕ) :
    (belHistPolicyOfAdmissible (X := X) N γ).step t =
      (γ.step (N + t)).comap (histFromBelHist N t) (measurable_histFromBelHist N t) := by rfl

/-- Splice an initial `N`-step policy `γInit` with a stationary belief-MDP policy `γ_stat`. -/
noncomputable def admissibleOfInitAndStat {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat] :
    AdmissiblePolicy Y U where
  step k :=
    if hk : k < N then γInit.step k hk
    else γ_stat.comap
      (fun h : FinMemHistory Y U k ↦
        (fwdPriorFin P μ₀ (k - N) (by omega) h.1 h.2,
         (fun i : Fin (N + 1) ↦ h.1 ⟨(k - N) + i.1, by omega⟩,
          fun j : Fin N ↦ h.2 ⟨(k - N) + j.1, by omega⟩)))
      ((measurable_fwdPriorFin P μ₀ (k - N) k (by omega)).prodMk
        ((measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (⟨(k - N) + i.1, by omega⟩ : Fin (k + 1))).comp
            measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j ↦
            (measurable_pi_apply (⟨(k - N) + j.1, by omega⟩ : Fin k)).comp
              measurable_snd)))
  isMarkov k := by
    split_ifs with hk
    · exact γInit.isMarkov k hk
    · infer_instance

theorem admissibleOfInitAndStat_step_lt {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat]
    (k : ℕ) (hk : k < N) :
    (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step k = γInit.step k hk := by
  dsimp only [admissibleOfInitAndStat]
  split_ifs
  rfl

theorem admissibleOfInitAndStat_step_add {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat]
    (t : ℕ) (h : FinMemHistory Y U (N + t)) :
    (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step (N + t) h =
      γ_stat (trajBelStateFin P μ₀ N t h.1 h.2) := by
  dsimp only [admissibleOfInitAndStat]
  split_ifs with hk
  · exact absurd hk (by omega)
  · rw [Kernel.comap_apply]
    congr 1
    dsimp only [trajBelStateFin]
    have hsub : N + t - N = t := Nat.add_sub_cancel_left N t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have hcongr : ∀ {s₁ s₂ : ℕ} (hs : s₁ = s₂) (h₁ : s₁ ≤ N + t) (h₂ : s₂ ≤ N + t),
          fwdPriorFin P μ₀ s₁ h₁ h.1 h.2 = fwdPriorFin P μ₀ s₂ h₂ h.1 h.2 := by
        intro s₁ s₂ hs h₁ h₂; subst hs; rfl
      exact hcongr hsub _ _
    · refine funext fun i ↦ congrArg h.1 (Fin.ext (by simp [hsub]))
    · refine funext fun j ↦ congrArg h.2 (Fin.ext (by simp [hsub]))

/-- Splice an initial `N`-step policy `γInit` with a stationary finite-memory policy `γN`. -/
noncomputable def admissibleOfInitAndFinMem {Y U : Type*} [MeasurableSpace Y]
    [MeasurableSpace U] (N : ℕ) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] : AdmissiblePolicy Y U where
  step k :=
    if hk : k < N then γInit.step k hk
    else γN.comap
      (fun h : FinMemHistory Y U k ↦
        (fun i : Fin (N + 1) ↦ h.1 ⟨(k - N) + i.1, by omega⟩,
         fun j : Fin N ↦ h.2 ⟨(k - N) + j.1, by omega⟩))
      ((measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (⟨(k - N) + i.1, by omega⟩ : Fin (k + 1))).comp
          measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (⟨(k - N) + j.1, by omega⟩ : Fin k)).comp
            measurable_snd))
  isMarkov k := by
    split_ifs with hk
    · exact γInit.isMarkov k hk
    · infer_instance

theorem admissibleOfInitAndFinMem_step_lt {Y U : Type*} [MeasurableSpace Y]
    [MeasurableSpace U] (N : ℕ) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] (k : ℕ) (hk : k < N) :
    (admissibleOfInitAndFinMem N γInit γN).step k = γInit.step k hk := by
  dsimp only [admissibleOfInitAndFinMem]
  split_ifs
  rfl

theorem admissibleOfInitAndFinMem_step_add {Y U : Type*} [MeasurableSpace Y]
    [MeasurableSpace U] (N : ℕ) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] (t : ℕ)
    (h : FinMemHistory Y U (N + t)) :
    (admissibleOfInitAndFinMem N γInit γN).step (N + t) h =
      γN (fun i : Fin (N + 1) ↦ h.1 ⟨t + i.1, by omega⟩,
          fun j : Fin N ↦ h.2 ⟨t + j.1, by omega⟩) := by
  dsimp only [admissibleOfInitAndFinMem]
  split_ifs with hk
  · exact absurd hk (by omega)
  · rw [Kernel.comap_apply]
    have hsub : N + t - N = t := Nat.add_sub_cancel_left N t
    congr 1
    refine Prod.ext (funext fun i ↦ congrArg h.1 (Fin.ext (by simp [hsub])))
      (funext fun j ↦ congrArg h.2 (Fin.ext (by simp [hsub])))

end TrajPrefix

end Papers.arxiv_2601_00151
