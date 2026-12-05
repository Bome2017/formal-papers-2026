module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21014.CyclicShiftMI

/-!
# Remark 6 Strict Leakage Gain and Explicit $N = 3, p = 7/10$ Witness

This module formalizes Remark 6 (`rem:shift_gain`, `main.tex:896–901`) of `arXiv:2607.21014v1`,
proving that both Protocol 2 per-server leakage measures (`shiftMaxLeakage` and `shiftMILeakage`)
strictly improve upon the worst-case Protocol 1 server (`s = N - 1`) for all $N \ge 3$ and
$p \in (1/2, 1]$, and verifying the explicit $N = 3$, $p = 7/10$ witness (`triangleShiftPartition`)
resolving the numerical and inequality discrepancy in Remark 6. All results in this module rely
solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.miLeakage_completeGraph_mono_idx`,
  `Papers.arxiv_2607_21014.miLeakage_completeGraph_pos_last`,
  `Papers.arxiv_2607_21014.miLeakage_completeGraph_le_last`: monotonicity of Protocol 1
  mutual information leakage with respect to server index on $K_N$ and strict positivity at the
  final server $v_N$ for $N \ge 3$ and $p \in (1/2, 1]$.
* `Papers.arxiv_2607_21014.shiftMaxLeakage_lt_last`,
  `Papers.arxiv_2607_21014.shiftMILeakage_lt_last`: Remark 6 strict worst-case leakage gain
  of Protocol 2 over Protocol 1 for all $N \ge 3$ and $p \in (1/2, 1]$.
* `Papers.arxiv_2607_21014.triangleShiftPartition`,
  `Papers.arxiv_2607_21014.triangleShiftMaxLeakage_seven_tenths`,
  `Papers.arxiv_2607_21014.triangle_lastMaxLeakage_seven_tenths`,
  `Papers.arxiv_2607_21014.triangleShiftMaxLeakage_seven_tenths_lt_last`: explicit $N = 3$,
  $p = 7 / 10$ witness showing exact mixture maximal leakage $\log_2(34 / 25)$ (attaining
  `eq:shift_max` with equality) strictly below Protocol 1 worst-case $\log_2(42 / 25)$.

## Source correspondence

* Remark 6 (`rem:shift_gain`, `main.tex:896–901`) of `main.tex`.

## Formalization Notes

* Remark 6 (`main.tex:899–900`) asserts that the exact per-server maximal leakage of Protocol 2 is
  strictly below `eq:shift_max`, citing $N = 3, p = 0.7$ with exact value $0.125$, bound $0.307$,
  and Protocol 1 worst-case $\varepsilon_{v_3}^{\max} = 0.452$. Under Protocol 2's cyclic
  relabeling $\sigma_R$, equality holds unconditionally in `eq:shift_max` for all $N \ge 3$ and
  $p \in [1/2, 1]$ (`shiftMaxLeakage_eq_bound`). At $N = 3, p = 7/10$, the exact value equals
  $\log_2(34/25)$ ($\ln(34/25) \approx 0.30748$ nats, $\log_2(34/25) \approx 0.44361$ bits) and
  the Protocol 1 worst-case is $\log_2(42/25)$ ($\ln(42/25) \approx 0.51879$ nats,
  $\log_2(42/25) \approx 0.74846$ bits), rather than $0.125$ and $0.452$.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory SimpleGraph

section Remark6Gain

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma measureReal_map_singleton {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) {f : Ω → α} (hf : AEMeasurable f μ) (a : α) :
    (μ.map f).real {a} = μ.real {ω | f ω = a} := by
  rw [Measure.real, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton a),
    Measure.real]
  rfl

/-- Remark 6 (maximal leakage strict gain): for $N \ge 3$ and $p \in (1 / 2, 1]$, every server's
Protocol 2 maximal leakage is strictly smaller than the Protocol 1 worst-case maximal leakage at
server `N - 1`. -/
theorem shiftMaxLeakage_lt_last (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) (n : V) :
    shiftMaxLeakage P p n <
      maxLeakage P p (P.completePartEquiv ⟨Fintype.card V - 1, by omega⟩) := by
  have hpIcc : p ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have h2p_pos : 0 < 2 * p - 1 := by linarith [hp.1]
  let sLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let s0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hmono : Monotone (maxLeakagePolySum p) := monotone_nat_of_le_succ fun U ↦ by
    rw [maxLeakagePolySum_succ]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hp_pos.le U) h2p_pos.le)
  have hle_last : ∀ s : Fin (Fintype.card V),
      maxLeakagePolySum p s.val ≤ maxLeakagePolySum p sLast.val := fun s ↦
    hmono (Nat.le_pred_of_lt s.isLt)
  have h0_lt : maxLeakagePolySum p s0.val < maxLeakagePolySum p sLast.val := by
    have hsuc := maxLeakagePolySum_succ p 0
    change maxLeakagePolySum p 0 < maxLeakagePolySum p (Fintype.card V - 1)
    have hlt1 : maxLeakagePolySum p 0 < maxLeakagePolySum p 1 := by
      rw [hsuc]
      exact lt_add_of_pos_right _ (mul_pos (pow_pos hp_pos 0) h2p_pos)
    exact lt_of_lt_of_le hlt1 (hmono (by omega))
  have hsum_lt :
      (∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val) <
        (Fintype.card V : ℝ) * maxLeakagePolySum p sLast.val := by
    have hN_sum : (Fintype.card V : ℝ) * maxLeakagePolySum p sLast.val =
        ∑ _s : Fin (Fintype.card V), maxLeakagePolySum p sLast.val := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN_sum]
    exact Finset.sum_lt_sum (fun s _ ↦ hle_last s) ⟨s0, Finset.mem_univ s0, h0_lt⟩
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_lt :
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val <
        maxLeakagePolySum p sLast.val := by
    calc (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val
        < (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * maxLeakagePolySum p sLast.val) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)
      _ = maxLeakagePolySum p sLast.val := by
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have : Nonempty (Fin (Fintype.card V)) := ⟨s0⟩
  have havg_pos :
      0 < (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val :=
    mul_pos (inv_pos.mpr hNpos) (Finset.sum_pos
      (fun s _ ↦ maxLeakagePolySum_pos hp_pos s.val) Finset.univ_nonempty)
  rw [shiftMaxLeakage_eq_bound hN P hpIcc n, maxLeakage_completeGraph_eq_polySum hN P hpIcc sLast]
  exact Real.logb_lt_logb (by norm_num) havg_pos havg_lt

private lemma mem_upstreamNeighbors_completePartEquiv_iff
    (P : SeqIndepPartition (completeGraph V)) (s t : Fin (Fintype.card V)) :
    P.completePartEquiv t ∈ P.upstreamNeighbors (P.completePartEquiv s) ↔ t < s := by
  rw [P.mem_upstreamNeighbors_iff, Fin.lt_def, P.partIdx_completePartEquiv,
    P.partIdx_completePartEquiv]
  constructor
  · rintro ⟨_, hlt⟩; exact hlt
  · intro hlt
    refine ⟨fun heq ↦ hlt.ne' (P.completePartEquiv.injective heq), hlt⟩

/-- Protocol 1 MI leakage on $K_N$ is monotone nondecreasing in the server index `s`. -/
theorem miLeakage_completeGraph_mono_idx (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {s t : Fin (Fintype.card V)} (hst : s ≤ t) :
    miLeakage P p (P.completePartEquiv s) ≤ miLeakage P p (P.completePartEquiv t) := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  let μ := protocolMeasure (completeGraph V) p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure hE hp
  let vs := P.completePartEquiv s
  let vt := P.completePartEquiv t
  let τ : V ≃ V := Equiv.swap vs vt
  let eEdge : ↥(completeGraph V).edgeFinset ≃ ↥(completeGraph V).edgeFinset :=
    { toFun := fun e ↦ ⟨Sym2.map τ e.1, by
        induction he : e.1 using Sym2.ind with | _ u v =>
        exact (completeGraph V).mem_edgeFinset.mpr
          (τ.injective.ne ((completeGraph V).mem_edgeFinset.mp (he ▸ e.2)))⟩
      invFun := fun e ↦ ⟨Sym2.map τ.symm e.1, by
        induction he : e.1 using Sym2.ind with | _ u v =>
        exact (completeGraph V).mem_edgeFinset.mpr
          (τ.symm.injective.ne ((completeGraph V).mem_edgeFinset.mp (he ▸ e.2)))⟩
      left_inv := fun ⟨d, _⟩ ↦ Subtype.ext (by
        induction d using Sym2.ind with | _ u v => simp)
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (by
        induction d using Sym2.ind with | _ u v => simp) }
  let incl : ↥(P.upstreamNeighbors vs) → ↥(P.upstreamNeighbors vt) := fun m ↦
    ⟨m.1, by
      have hm_v : P.completePartEquiv (P.completePartEquiv.symm m.1) = m.1 :=
        Equiv.apply_symm_apply _ _
      have hm_mem : P.completePartEquiv (P.completePartEquiv.symm m.1) ∈ P.upstreamNeighbors vs :=
        hm_v.symm ▸ m.2
      have hlt : P.completePartEquiv.symm m.1 < s :=
        (mem_upstreamNeighbors_completePartEquiv_iff P s _).mp hm_mem
      have hmem_t : P.completePartEquiv (P.completePartEquiv.symm m.1) ∈ P.upstreamNeighbors vt :=
        (mem_upstreamNeighbors_completePartEquiv_iff P t _).mpr (lt_of_lt_of_le hlt hst)
      rwa [hm_v] at hmem_t⟩
  let proj : (↥(P.upstreamNeighbors vt) → ZMod 2) → (↥(P.upstreamNeighbors vs) → ZMod 2) :=
    fun qt m ↦ qt (incl m)
  let φ : ProtocolOutcome (completeGraph V) ≃ ProtocolOutcome (completeGraph V) :=
    { toFun := fun ω ↦ ⟨eEdge ω.desiredEdge,
        fun e' ↦ ω.storedFile (eEdge.symm e'), fun v ↦ ω.clientCoin (τ v)⟩
      invFun := fun ω ↦ ⟨eEdge.symm ω.desiredEdge,
        fun e' ↦ ω.storedFile (eEdge e'), fun v ↦ ω.clientCoin (τ v)⟩
      left_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.symm_apply_apply _ _)
        (funext fun _ ↦ by simp) (funext fun v ↦ by simp [τ])
      right_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.apply_symm_apply _ _)
        (funext fun _ ↦ by simp) (funext fun v ↦ by simp [τ]) }
  have hmeas : ∀ ω : ProtocolOutcome (completeGraph V),
      μ.real {φ ω} = μ.real {ω} := fun ω ↦ by
    have hprod : (∏ v : V, if (φ ω).clientCoin v = 0 then p else 1 - p) =
        ∏ v : V, if ω.clientCoin v = 0 then p else 1 - p :=
      Equiv.prod_comp τ (fun v ↦ if ω.clientCoin v = 0 then p else 1 - p)
    rw [protocolMeasure_real_singleton hE hp, protocolMeasure_real_singleton hE hp, hprod]
  have hq_eq : ∀ ω : ProtocolOutcome (completeGraph V),
      proj (queryUp P vt (φ ω)) = queryUp P vs ω := fun ω ↦ by
    ext m
    change queryUp P vt (φ ω) (incl m) = queryUp P vs ω m
    rw [queryUp_apply, queryUp_apply]
    have hm_idx : P.completePartEquiv.symm m.1 < s := by
      have hm_v : P.completePartEquiv (P.completePartEquiv.symm m.1) = m.1 :=
        Equiv.apply_symm_apply _ _
      exact (mem_upstreamNeighbors_completePartEquiv_iff P s _).mp (hm_v.symm ▸ m.2)
    have hm_ne_vs : m.1 ≠ vs := fun h ↦
      hm_idx.ne (by rw [h]; exact P.completePartEquiv.symm_apply_apply s)
    have hm_ne_vt : m.1 ≠ vt := fun h ↦ by
      have h' : P.completePartEquiv.symm m.1 = t := by
        rw [h]; exact P.completePartEquiv.symm_apply_apply t
      exact (not_lt_of_ge hst) (h' ▸ hm_idx)
    have hτm : τ m.1 = m.1 := Equiv.swap_apply_of_ne_of_ne hm_ne_vs hm_ne_vt
    have hτvs : τ vs = vt := Equiv.swap_apply_left vs vt
    have hed : ((eEdge ω.desiredEdge : ↥(completeGraph V).edgeFinset) : Sym2 V) =
        s(m.1, vt) ↔ (ω.desiredEdge : Sym2 V) = s(m.1, vs) := by
      change Sym2.map τ ω.desiredEdge.1 = s(m.1, vt) ↔ ω.desiredEdge.1 = s(m.1, vs)
      conv_lhs => rw [← hτm, ← hτvs]
      rcases ω with ⟨d, W, c⟩
      induction d.1 using Sym2.ind with | _ a b =>
      rw [show Sym2.map τ s(a, b) = s(τ a, τ b) from rfl]
      simp only [Sym2.eq_iff, τ.injective.eq_iff]
    change ω.clientCoin (τ m.1) + (if ((eEdge ω.desiredEdge :
          ↥(completeGraph V).edgeFinset) : Sym2 V) = s(m.1, vt) then 1 else 0) =
        ω.clientCoin m.1 + (if (ω.desiredEdge : Sym2 V) = s(m.1, vs) then 1 else 0)
    rw [hτm, if_congr hed rfl rfl]
  have hjoint : ∀ e q,
      μ.real {ω | ω.desiredEdge = e ∧ queryUp P vs ω = q} =
        μ.real {ω | eEdge.symm ω.desiredEdge = e ∧ proj (queryUp P vt ω) = q} := by
    intro e q
    rw [protocolMeasure_real_eq_sum hE hp, protocolMeasure_real_eq_sum hE hp]
    conv_rhs => rw [← φ.sum_comp]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [hmeas ω]
    have hiff : ω ∈ {ω' : ProtocolOutcome (completeGraph V) |
          ω'.desiredEdge = e ∧ queryUp P vs ω' = q} ↔
        φ ω ∈ {ω' : ProtocolOutcome (completeGraph V) |
          eEdge.symm ω'.desiredEdge = e ∧ proj (queryUp P vt ω') = q} := by
      change (ω.desiredEdge = e ∧ queryUp P vs ω = q) ↔
        (eEdge.symm (eEdge ω.desiredEdge) = e ∧ proj (queryUp P vt (φ ω)) = q)
      rw [eEdge.symm_apply_apply, hq_eq ω]
    exact if_ctx_congr hiff (fun _ ↦ rfl) (fun _ ↦ rfl)
  let θ : ProtocolOutcome (completeGraph V) → ↥(completeGraph V).edgeFinset :=
    ProtocolOutcome.desiredEdge
  have hθ_m : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hQs_m : AEMeasurable (queryUp P vs) μ := Measurable.of_discrete.aemeasurable
  have hQt_m : AEMeasurable (queryUp P vt) μ := Measurable.of_discrete.aemeasurable
  have hmap_eq :
      μ.map (fun ω ↦ (θ ω, queryUp P vs ω)) =
        μ.map (fun ω ↦ ((eEdge.symm ∘ θ) ω, (proj ∘ queryUp P vt) ω)) := by
    refine Measure.ext_of_singleton fun ⟨e, q⟩ ↦ ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change (μ.map fun ω ↦ (θ ω, queryUp P vs ω)).real {(e, q)} =
      (μ.map fun ω ↦ ((eEdge.symm ∘ θ) ω, (proj ∘ queryUp P vt) ω)).real {(e, q)}
    rw [Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have h1 : (fun ω ↦ (θ ω, queryUp P vs ω)) ⁻¹' {(e, q)} =
        {ω | ω.desiredEdge = e ∧ queryUp P vs ω = q} := by
      ext ω; simp [θ, Prod.ext_iff]
    have h2 : (fun ω ↦ ((eEdge.symm ∘ θ) ω, (proj ∘ queryUp P vt) ω)) ⁻¹' {(e, q)} =
        {ω | eEdge.symm ω.desiredEdge = e ∧ proj (queryUp P vt ω) = q} := by
      ext ω; simp [θ, Prod.ext_iff]
    rw [h1, h2]
    exact hjoint e q
  have hmi_eq :
      InformationTheory.mutualInfoRV θ (queryUp P vs) μ =
        InformationTheory.mutualInfoRV (eEdge.symm ∘ θ) (proj ∘ queryUp P vt) μ := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, hmap_eq]
  rw [miLeakage_eq_mutualInfo_queryUp P hE hp vs, miLeakage_eq_mutualInfo_queryUp P hE hp vt]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hdpi := InformationTheory.mutualInfoRV_comp_le (X := θ) (Y := queryUp P vt) (P := μ)
    (f := eEdge.symm) (g := proj) hθ_m hQt_m Measurable.of_discrete Measurable.of_discrete
  have hfin := InformationTheory.mutualInfoRV_ne_top_of_fintype θ (queryUp P vt) μ
  have hle_raw := hmi_eq.le.trans hdpi
  exact (ENNReal.toReal_le_toReal
    (InformationTheory.mutualInfoRV_ne_top_of_fintype θ (queryUp P vs) μ) hfin).mpr hle_raw

/-- Protocol 1 MI leakage on $K_N$ at the final server `N - 1` is strictly positive whenever
$N \ge 3$ and $p \in (1 / 2, 1]$. -/
theorem miLeakage_completeGraph_pos_last (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    0 < miLeakage P p (P.completePartEquiv ⟨Fintype.card V - 1, by omega⟩) := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hE := edgeFinset_nonempty_completeGraph (by omega : 2 ≤ Fintype.card V)
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  let μ := protocolMeasure (completeGraph V) p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure hE hp01
  let sLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let nLast := P.completePartEquiv sLast
  have hnonneg := miLeakage_nonneg P hE hp01 nLast
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hzero' := hzero.symm
  rw [miLeakage_eq_mutualInfo_queryUp P hE hp01 nLast, div_eq_zero_iff] at hzero'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have htoReal : (InformationTheory.mutualInfoRV ProtocolOutcome.desiredEdge
      (queryUp P nLast) μ).toReal = 0 := hzero'.resolve_right hlog
  have hfin := InformationTheory.mutualInfoRV_ne_top_of_fintype
    (ProtocolOutcome.desiredEdge : ProtocolOutcome (completeGraph V) → _) (queryUp P nLast) μ
  have hmi0 : InformationTheory.mutualInfoRV
      (ProtocolOutcome.desiredEdge : ProtocolOutcome (completeGraph V) → _)
      (queryUp P nLast) μ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right hfin
  have hind : (ProtocolOutcome.desiredEdge : ProtocolOutcome (completeGraph V) → _) ⟂ᵢ[μ]
      queryUp P nLast :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp hmi0
  let v0 := P.completePartEquiv ⟨0, by omega⟩
  let v1 := P.completePartEquiv ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := fun h ↦ by
    have := congrArg Fin.val (P.completePartEquiv.injective h); simp at this
  have hv0L : v0 ≠ nLast := fun h ↦ by
    have := congrArg Fin.val (P.completePartEquiv.injective h)
    change 0 = Fintype.card V - 1 at this; omega
  have hv1L : v1 ≠ nLast := fun h ↦ by
    have := congrArg Fin.val (P.completePartEquiv.injective h)
    change 1 = Fintype.card V - 1 at this; omega
  let e1 : ↥(completeGraph V).edgeFinset :=
    ⟨s(v0, v1), (completeGraph V).mem_edgeFinset.mpr hv01⟩
  let e2 : ↥(completeGraph V).edgeFinset :=
    ⟨s(v0, nLast), (completeGraph V).mem_edgeFinset.mpr hv0L⟩
  have hμ1 : μ (ProtocolOutcome.desiredEdge ⁻¹' {e1} ∩ queryUp P nLast ⁻¹' {0}) =
      μ (ProtocolOutcome.desiredEdge ⁻¹' {e1}) * μ (queryUp P nLast ⁻¹' {0}) :=
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      {e1} {0} trivial MeasurableSet.of_discrete
  have hμ2 : μ (ProtocolOutcome.desiredEdge ⁻¹' {e2} ∩ queryUp P nLast ⁻¹' {0}) =
      μ (ProtocolOutcome.desiredEdge ⁻¹' {e2}) * μ (queryUp P nLast ⁻¹' {0}) :=
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      {e2} {0} trivial MeasurableSet.of_discrete
  have hr1 : μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e1} ∩ queryUp P nLast ⁻¹' {0}) =
      μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e1}) * μ.real (queryUp P nLast ⁻¹' {0}) := by
    rw [Measure.real, hμ1, ENNReal.toReal_mul]; rfl
  have hr2 : μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e2} ∩ queryUp P nLast ⁻¹' {0}) =
      μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e2}) * μ.real (queryUp P nLast ⁻¹' {0}) := by
    rw [Measure.real, hμ2, ENNReal.toReal_mul]; rfl
  have he1_prob : μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e1} ∩ queryUp P nLast ⁻¹' {0}) =
      ((completeGraph V).edgeFinset.card : ℝ)⁻¹ * p ^ (Fintype.card V - 1) := by
    have hset : ProtocolOutcome.desiredEdge ⁻¹' {e1} ∩ queryUp P nLast ⁻¹' {0} =
        {ω : ProtocolOutcome (completeGraph V) |
          ω.desiredEdge = e1 ∧ queryUp P nLast ω = 0} := rfl
    have he1_not : (e1 : Sym2 V) ∉ P.upstreamEdges nLast := fun hmem ↦ by
      obtain ⟨m, _, hm_eq⟩ := P.mem_upstreamEdges_iff.mp hmem
      rcases Sym2.eq_iff.mp hm_eq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hv1L h2.symm
      · exact hv0L h2.symm
    rw [hset, prob_desiredEdge_queryUp P hE hp01 nLast e1 0,
      upQueryCondProb_of_not_mem_upstreamEdges P p nLast he1_not 0, noHitUpProb_def,
      hammingNorm_zero, Nat.sub_zero, pow_zero, mul_one, P.upstreamDeg_completePartEquiv sLast]
  have he2_prob : μ.real (ProtocolOutcome.desiredEdge ⁻¹' {e2} ∩ queryUp P nLast ⁻¹' {0}) =
      ((completeGraph V).edgeFinset.card : ℝ)⁻¹ * ((1 - p) * p ^ (Fintype.card V - 2)) := by
    have hset : ProtocolOutcome.desiredEdge ⁻¹' {e2} ∩ queryUp P nLast ⁻¹' {0} =
        {ω : ProtocolOutcome (completeGraph V) |
          ω.desiredEdge = e2 ∧ queryUp P nLast ω = 0} := rfl
    have hv0_up : v0 ∈ P.upstreamNeighbors nLast :=
      (mem_upstreamNeighbors_completePartEquiv_iff P sLast ⟨0, by omega⟩).mpr (by
        change 0 < Fintype.card V - 1; omega)
    rw [hset, prob_desiredEdge_queryUp P hE hp01 nLast e2 0,
      upQueryCondProb_of_eq_upstreamEdge P p nLast ⟨v0, hv0_up⟩ rfl 0,
      hitUpProb_def, hammingNorm_add_single_one,
      Pi.zero_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 2) ≠ 1)),
      hammingNorm_zero, zero_add, P.upstreamDeg_completePartEquiv sLast,
      show (Fintype.card V - 1 : ℕ) - 1 = Fintype.card V - 2 by omega, pow_one]
    ring
  rw [desiredEdge_prob hE hp01 e1] at hr1
  rw [desiredEdge_prob hE hp01 e2] at hr2
  have hK0 : ((completeGraph V).edgeFinset.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
  have heq_p : p ^ (Fintype.card V - 1) = (1 - p) * p ^ (Fintype.card V - 2) := by
    have h1 : ((completeGraph V).edgeFinset.card : ℝ)⁻¹ * p ^ (Fintype.card V - 1) =
        ((completeGraph V).edgeFinset.card : ℝ)⁻¹ * ((1 - p) * p ^ (Fintype.card V - 2)) := by
      rw [← he1_prob, ← he2_prob, hr1, hr2]
    exact mul_left_cancel₀ hK0 h1
  have hpow_succ : p ^ (Fintype.card V - 1) = p * p ^ (Fintype.card V - 2) := by
    conv_lhs => rw [show Fintype.card V - 1 = (Fintype.card V - 2) + 1 by omega, pow_succ']
  rw [hpow_succ] at heq_p
  have hpow_pos : 0 < p ^ (Fintype.card V - 2) := pow_pos (by linarith [hp.1]) _
  have hp_eq : p = 1 - p := mul_right_cancel₀ hpow_pos.ne' heq_p
  linarith [hp.1]

/-- Protocol 1 MI leakage on $K_N$ attains its maximum at the final server `N - 1`. -/
theorem miLeakage_completeGraph_le_last (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : V) :
    miLeakage P p n ≤ miLeakage P p (P.completePartEquiv ⟨Fintype.card V - 1, by omega⟩) := by
  let s := P.completePartEquiv.symm n
  rw [← P.completePartEquiv.apply_symm_apply n]
  exact miLeakage_completeGraph_mono_idx hN P hp (Nat.le_pred_of_lt s.isLt)

/-- Remark 6 (MI leakage strict gain): for $N \ge 3$ and $p \in (1 / 2, 1]$, every server's
Protocol 2 MI leakage is strictly smaller than the Protocol 1 worst-case MI leakage at server
`N - 1`. -/
theorem shiftMILeakage_lt_last (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) (n : V) :
    shiftMILeakage P p n <
      miLeakage P p (P.completePartEquiv ⟨Fintype.card V - 1, by omega⟩) := by
  have hN2 : 2 ≤ Fintype.card V := by omega
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hpIcc : p ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  let sLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let s0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  have h0_lt : miLeakage P p (P.completePartEquiv s0) <
      miLeakage P p (P.completePartEquiv sLast) := by
    rw [miLeakage_completeGraph_zero hN2 P hpIcc]
    exact miLeakage_completeGraph_pos_last hN P hp
  have hle_last : ∀ s : Fin (Fintype.card V),
      miLeakage P p (P.completePartEquiv s) ≤ miLeakage P p (P.completePartEquiv sLast) :=
    fun s ↦ miLeakage_completeGraph_mono_idx hN2 P hp01 (Nat.le_pred_of_lt s.isLt)
  have hsum_lt :
      (∑ s : Fin (Fintype.card V), miLeakage P p (P.completePartEquiv s)) <
        (Fintype.card V : ℝ) * miLeakage P p (P.completePartEquiv sLast) := by
    have hN_sum : (Fintype.card V : ℝ) * miLeakage P p (P.completePartEquiv sLast) =
        ∑ _s : Fin (Fintype.card V), miLeakage P p (P.completePartEquiv sLast) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN_sum]
    exact Finset.sum_lt_sum (fun s _ ↦ hle_last s) ⟨s0, Finset.mem_univ s0, h0_lt⟩
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  calc shiftMILeakage P p n
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          miLeakage P p (P.completePartEquiv s) := shiftMILeakage_le_avg hN2 P hp01 n
    _ < (Fintype.card V : ℝ)⁻¹ *
          ((Fintype.card V : ℝ) * miLeakage P p (P.completePartEquiv sLast)) :=
        mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)
    _ = miLeakage P p (P.completePartEquiv sLast) := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

end Remark6Gain

section TriangleSevenTenthsWitness

/-- Explicit canonical sequential independent-set partition of the triangle $K_3$ (`Fin 3`),
with singleton parts $\{0\}, \{1\}, \{2\}$. -/
def triangleShiftPartition : SeqIndepPartition (completeGraph (Fin 3)) where
  numParts := 3
  parts s := {s}
  parts_nonempty s := ⟨s, Finset.mem_singleton_self s⟩
  pairwise_disjoint s t hst := by simp [hst]
  biUnion_eq_univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and, iff_true]
    exact ⟨v, rfl⟩
  isIndepSet_parts s := by
    intro u hu v hv hne
    rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) hne
  exists_adj_of_lt s t hst v hv := by
    rw [Finset.mem_singleton] at hv
    exact ⟨s, Finset.mem_singleton_self s, hv ▸ hst.ne⟩

theorem triangleShiftPartition_completePartEquiv (s : Fin 3) :
    triangleShiftPartition.completePartEquiv s = s := by
  have hmem : triangleShiftPartition.completePartEquiv s ∈
      triangleShiftPartition.parts ⟨s.val, by
        rw [triangleShiftPartition.numParts_completeGraph]; exact s.isLt⟩ :=
    triangleShiftPartition.completePartEquiv_mem_parts s
  change triangleShiftPartition.completePartEquiv s ∈ ({⟨s.val, s.isLt⟩} : Finset (Fin 3)) at hmem
  simpa using hmem

/-- Explicit evaluation at $N = 3, p = 7 / 10$ of Remark 6 (`rem:shift_gain`): the exact
per-server maximal leakage of Protocol 2 equals the Theorem 4(i) bound $\log_2(34 / 25)$ (i.e.,
$\ln(34 / 25) \approx 0.30748$ nats, $\log_2(34 / 25) \approx 0.44361$ bits, not $0.125$). -/
theorem triangleShiftMaxLeakage_seven_tenths (n : Fin 3) :
    shiftMaxLeakage triangleShiftPartition (7 / 10) n = Real.logb 2 (34 / 25) := by
  have hN : 3 ≤ Fintype.card (Fin 3) := by simp
  have hp : (7 / 10 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  rw [shiftMaxLeakage_eq_bound hN triangleShiftPartition hp n]
  congr 1
  have hsum : (∑ s : Fin (Fintype.card (Fin 3)), maxLeakagePolySum (7 / 10) s.val) =
      ∑ s : Fin 3, maxLeakagePolySum (7 / 10) s.val :=
    Equiv.sum_comp (finCongr (Fintype.card_fin 3))
      (fun s : Fin 3 ↦ maxLeakagePolySum (7 / 10) s.val)
  rw [hsum, Fin.sum_univ_three, maxLeakagePolySum_def, maxLeakagePolySum_def, maxLeakagePolySum_def]
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, show Finset.Icc 1 0 = ∅ by decide,
    show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 1 2 = {1, 2} by decide]
  norm_num

/-- Explicit evaluation at $N = 3, p = 7 / 10$ of Protocol 1 worst-case maximal leakage at $v_3$:
$\varepsilon_{v_3}^{\max} = \log_2(42 / 25)$ ($\ln(42 / 25) \approx 0.51879$ nats,
$\log_2(42 / 25) \approx 0.74846$ bits, not $0.452$). -/
theorem triangle_lastMaxLeakage_seven_tenths :
    maxLeakage triangleShiftPartition (7 / 10) 2 = Real.logb 2 (42 / 25) := by
  have hN : 3 ≤ Fintype.card (Fin 3) := by simp
  have hp : (7 / 10 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  have h2 : triangleShiftPartition.completePartEquiv (Fin.cast (Fintype.card_fin 3).symm 2) = 2 :=
    triangleShiftPartition_completePartEquiv 2
  rw [← h2, maxLeakage_completeGraph_eq_polySum hN triangleShiftPartition hp
      (Fin.cast (Fintype.card_fin 3).symm 2),
    maxLeakagePolySum_def, show ((Fin.cast (Fintype.card_fin 3).symm (2 : Fin 3)) : ℕ) = 2 from rfl,
    show Finset.Icc 1 2 = {1, 2} by decide]
  norm_num

/-- Strict worst-case improvement witness at $N = 3, p = 7 / 10$:
$\log_2(34 / 25) < \log_2(42 / 25)$. -/
theorem triangleShiftMaxLeakage_seven_tenths_lt_last (n : Fin 3) :
    shiftMaxLeakage triangleShiftPartition (7 / 10) n <
      maxLeakage triangleShiftPartition (7 / 10) 2 := by
  rw [triangleShiftMaxLeakage_seven_tenths n, triangle_lastMaxLeakage_seven_tenths]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end TriangleSevenTenthsWitness

end Papers.arxiv_2607_21014
