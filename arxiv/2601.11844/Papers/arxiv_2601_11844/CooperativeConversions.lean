module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.CooperativeMarkov

import Mathlib.Data.Fintype.BigOperators

/-!
# Cyclic-Shift Bit Extraction from Cooperative Block Codes to MapReduce Shuffle Codes

Provides `exists_shiftedShuffleCode_of_coopBlockCode`, extracting a combinatorial
`MapReduceShuffleCode` (`B = 1`) from any `CoopBlockCode` with `2 ^ A ≤ L m` via cyclic shifts
and Markov averaging at power budget `2 * K * P` and error probability at most `2 * ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

private def ivaToMsgIdx {K r : ℕ} (m : CoopMsgIdx K r) :
    Fin K × Fin (Nat.choose K r * 1) :=
  (m.1.1, combinatorialFileEquiv K r 1 (⟨m.1.2, m.2.1⟩, 0))

private def msgIdxToIva {K r : ℕ}
    (p : (k : Fin K) × {i : Fin (Nat.choose K r * 1) // i ∉ combinatorialFileAssignment K r 1 k}) :
    CoopMsgIdx K r :=
  ⟨(p.1, ((combinatorialFileEquiv K r 1).symm p.2.1).1.1),
    ((combinatorialFileEquiv K r 1).symm p.2.1).1.2,
    fun h ↦ p.2.2 ((mem_combinatorialFileAssignment_iff).mpr h)⟩

private def coopMsgEquivMissingIva (K r : ℕ) :
    CoopMsgIdx K r ≃
      (k : Fin K) × {i : Fin (Nat.choose K r * 1) // i ∉ combinatorialFileAssignment K r 1 k} where
  toFun m := ⟨m.1.1, ⟨(ivaToMsgIdx m).2, fun h ↦ by
    rw [mem_combinatorialFileAssignment_iff] at h
    dsimp [ivaToMsgIdx] at h
    rw [Equiv.symm_apply_apply] at h
    exact m.2.2 h⟩⟩
  invFun p := msgIdxToIva p
  left_inv m := Subtype.ext (Prod.ext rfl (by
    dsimp [msgIdxToIva, ivaToMsgIdx]
    rw [Equiv.symm_apply_apply]))
  right_inv p := by
    rcases p with ⟨k, ⟨i, hi⟩⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    dsimp [ivaToMsgIdx, msgIdxToIva]
    have h0 : ((combinatorialFileEquiv K r 1).symm i).2 = 0 := Fin.ext (by omega)
    calc
      combinatorialFileEquiv K r 1 (⟨((combinatorialFileEquiv K r 1).symm i).1.1,
            ((combinatorialFileEquiv K r 1).symm i).1.2⟩, 0)
          = combinatorialFileEquiv K r 1 ((combinatorialFileEquiv K r 1).symm i) := by
              congr 1
              exact Prod.ext rfl h0.symm
      _ = i := (combinatorialFileEquiv K r 1).apply_symm_apply i

private def bitsEquivPow2Clean (A : ℕ) : (Fin A → Bool) ≃ Fin (2 ^ A) :=
  Fintype.equivFinOfCardEq (by simp)

private def shiftFin {L : ℕ} (u : Fin L) : Fin L ≃ Fin L where
  toFun x := ⟨(u.1 + x.1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
  invFun y := ⟨(L - u.1 % L + y.1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
  left_inv x := Fin.ext (by
    dsimp only
    have hu : u.1 < L := u.2
    have hx : x.1 < L := x.2
    rw [Nat.mod_eq_of_lt hu]
    have hadd : (L - u.1 + (u.1 + x.1) % L) % L = (L - u.1 + (u.1 + x.1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hadd]
    have heq : L - u.1 + (u.1 + x.1) = x.1 + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx])
  right_inv y := Fin.ext (by
    dsimp only
    have hu : u.1 < L := u.2
    have hy : y.1 < L := y.2
    rw [Nat.mod_eq_of_lt hu]
    have hadd : (u.1 + (L - u.1 + y.1) % L) % L = (u.1 + (L - u.1 + y.1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hadd]
    have heq : u.1 + (L - u.1 + y.1) = y.1 + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy])

private lemma sum_shiftPi_f {K r : ℕ} {L : CoopMsgIdx K r → ℕ}
    (x : ∀ m : CoopMsgIdx K r, Fin (L m))
    (g : (∀ m : CoopMsgIdx K r, Fin (L m)) → ℝ) :
    (∑ u : (∀ m : CoopMsgIdx K r, Fin (L m)), g (fun m ↦ shiftFin (u m) (x m))) =
      ∑ w : (∀ m : CoopMsgIdx K r, Fin (L m)), g w := by
  let σ : (∀ m : CoopMsgIdx K r, Fin (L m)) ≃ (∀ m : CoopMsgIdx K r, Fin (L m)) :=
    Equiv.piCongrRight fun m ↦
      { toFun := fun u ↦ shiftFin u (x m)
        invFun := fun w ↦ ⟨(L m - (x m).1 % L m + w.1) % L m,
          Nat.mod_lt _ (Nat.zero_lt_of_lt (x m).2)⟩
        left_inv := fun u ↦ Fin.ext (by
          have hu : u.1 < L m := u.2
          have hx : (x m).1 < L m := (x m).2
          rw [Nat.mod_eq_of_lt hx]
          dsimp [shiftFin]
          have hadd : (L m - (x m).1 + (u.1 + (x m).1) % L m) % L m =
              (L m - (x m).1 + (u.1 + (x m).1)) % L m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hadd]
          have heq : L m - (x m).1 + (u.1 + (x m).1) = u.1 + L m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu])
        right_inv := fun w ↦ Fin.ext (by
          have hw : w.1 < L m := w.2
          have hx : (x m).1 < L m := (x m).2
          rw [Nat.mod_eq_of_lt hx]
          dsimp [shiftFin]
          have hadd : ((L m - (x m).1 + w.1) % L m + (x m).1) % L m =
              ((L m - (x m).1 + w.1) + (x m).1) % L m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hadd]
          have heq : L m - (x m).1 + w.1 + (x m).1 = w.1 + L m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hw]) }
  exact σ.sum_comp g

private lemma coopMsgMeasure_singleton_real {K r : ℕ} (L : CoopMsgIdx K r → ℕ)
    (hL : ∀ m, 1 ≤ L m) (w : ∀ m : CoopMsgIdx K r, Fin (L m)) :
    (coopMsgMeasure L hL).real {w} =
      (Fintype.card (∀ m : CoopMsgIdx K r, Fin (L m)) : ℝ)⁻¹ := by
  rw [coopMsgMeasure_def]
  have hsing : ({w} : Set (∀ m : CoopMsgIdx K r, Fin (L m))) =
      Set.univ.pi fun m ↦ ({w m} : Set (Fin (L m))) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [Measure.real, hsing, Measure.pi_pi]
  have hterm : ∀ m : CoopMsgIdx K r,
      (@PMF.uniformFintype (Fin (L m)) inferInstance ⟨⟨0, hL m⟩⟩).toMeasure {w m} =
        (L m : ℝ≥0∞)⁻¹ := by
    intro m
    let _ : Nonempty (Fin (L m)) := ⟨⟨0, hL m⟩⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin]
  simp_rw [hterm]
  have hprod : (∏ m : CoopMsgIdx K r, (L m : ℝ≥0∞)⁻¹) =
      ((Fintype.card (∀ m : CoopMsgIdx K r, Fin (L m)) : ℝ≥0∞))⁻¹ := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Nat.cast_prod,
      ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
  rw [hprod, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Converts a cooperative block code `code` of blocklength `n` with `2 ^ A ≤ L m` into a
combinatorial MapReduce shuffle code (`B = 1`) of the same blocklength `n` at power budget
`2 * K * P` and error probability at most `2 * ε` whenever `code.errorProb < ε` (`0 < ε`). -/
lemma exists_shiftedShuffleCode_of_coopBlockCode {K r n A : ℕ} (hK : 1 ≤ K)
    {L : CoopMsgIdx K r → ℕ} (hLA : ∀ m, 2 ^ A ≤ L m) (code : CoopBlockCode K r n L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ} (hP : 0 < P)
    (hPow : code.SatisfiesPower (fun m ↦ le_trans (Nat.one_le_pow A 2 (by norm_num)) (hLA m))
      μ P)
    {ε : ℝ} (hε : 0 < ε)
    (hErr : code.errorProb (fun m ↦ le_trans (Nat.one_le_pow A 2 (by norm_num)) (hLA m)) μ < ε) :
    ∃ c_sh : MapReduceShuffleCode K (Nat.choose K r * 1) A n (combinatorialFileAssignment K r 1),
      c_sh.SatisfiesPower μ (2 * (K : ℝ) * P) ∧ c_sh.errorProb μ ≤ 2 * ε := by
  let hL : ∀ m, 1 ≤ L m := fun m ↦ le_trans (Nat.one_le_pow A 2 (by norm_num)) (hLA m)
  let _ : IsProbabilityMeasure (coopMsgMeasure L hL) := isProbabilityMeasure_coopMsgMeasure L hL
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let ν : Measure (ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    (channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)
  let _ : IsProbabilityMeasure ν := inferInstance
  let W := ∀ m : CoopMsgIdx K r, Fin (L m)
  let V := Fin K → Fin (Nat.choose K r * 1) → Fin A → Bool
  have hcP := (code.satisfiesPower_iff hL μ P).mp hPow
  have hcP_int : ∀ (u : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) ((coopMsgMeasure L hL).prod ν) := by
    intro u t
    rw [← coopSampleMeasure_def]
    exact hcP.2.1 u t
  have hsing_ne : ∀ w : W, coopMsgMeasure L hL {w} ≠ 0 := by
    intro w
    have hr := coopMsgMeasure_singleton_real L hL w
    intro hz
    have hr' : (coopMsgMeasure L hL).real {w} = 0 := by rw [Measure.real, hz, ENNReal.toReal_zero]
    rw [hr'] at hr
    have hpos : (0 : ℝ) < (Fintype.card W : ℝ)⁻¹ := by
      have hcard : 0 < Fintype.card W := by
        rw [Fintype.card_pi]
        exact Finset.prod_pos fun m _ ↦ by simpa [Fintype.card_fin] using Nat.succ_le_iff.mp (hL m)
      exact inv_pos.mpr (Nat.cast_pos.mpr hcard)
    linarith
  have hint_full : ∀ (u : Fin K) (t : Fin n) (w : W),
      Integrable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        ‖code.txSignal (w, ω_ch) u t‖ ^ 2) ν := by
    intro u t w
    have hm : ∀ w0 : W,
        AEStronglyMeasurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          ‖code.txSignal (w0, ω_ch) u t‖ ^ 2) ν := by
      intro w0
      have htx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          code.txSignal (w0, ω_ch) u t) := by
        have heq :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                code.txSignal (w0, ω_ch) u t) =
              fun ω_ch ↦ code.enc u (fun m ↦ w0 m.1) ω_ch.1 t := by
          ext ω_ch
          rw [CoopBlockCode.txSignal_apply]
        rw [heq]
        exact ((measurable_pi_apply t).comp (code.measurable_enc u _)).comp measurable_fst
      exact ((continuous_pow 2).comp continuous_norm).measurable.comp htx |>.aestronglyMeasurable
    exact (integrable_uniform_prod_iff (coopMsgMeasure L hL) hsing_ne ν
      (f := fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) hm).mp (hcP_int u t) w
  let E_k : Fin K → W → ℝ := fun k w ↦
    ∑ t : Fin n, ∫ ω_ch, ‖code.txSignal (w, ω_ch) k t‖ ^ 2 ∂ν
  have hE_nn : ∀ k w, 0 ≤ E_k k w := fun k w ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hE_sum : ∀ k : Fin K,
      (∑ w : W, (coopMsgMeasure L hL).real {w} * E_k k w) ≤ (n : ℝ) * P := by
    intro k
    calc
      (∑ w : W, (coopMsgMeasure L hL).real {w} * E_k k w)
          = ∑ t : Fin n, ∑ w : W,
              (coopMsgMeasure L hL).real {w} * ∫ ω_ch, ‖code.txSignal (w, ω_ch) k t‖ ^ 2 ∂ν := by
            simp_rw [E_k, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ t : Fin n, ∫ ω, ‖code.txSignal ω k t‖ ^ 2 ∂coopSampleMeasure n L hL μ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [coopSampleMeasure_def]
            exact (integral_uniform_prod (coopMsgMeasure L hL) ν (hcP_int k t)).symm
      _ ≤ (n : ℝ) * P := hcP.2.2 k
  let errSet : W → Set (ChannelRealization K n × (Fin n → Fin K → ℂ)) := fun w ↦
    {ω_ch | ∃ m : CoopMsgIdx K r,
      code.dec m (fun m' ↦ w m'.1) (code.rxSignal (w, ω_ch) m.1.1) ω_ch.1 ≠ w m}
  have herrSet_meas : ∀ w : W, MeasurableSet (errSet w) := by
    intro w
    have hset_eq :
        errSet w = ⋃ m : CoopMsgIdx K r,
          {ω_ch | code.dec m (fun m' ↦ w m'.1) (code.rxSignal (w, ω_ch) m.1.1) ω_ch.1 ≠ w m} := by
      ext ω_ch; simp [errSet]
    rw [hset_eq]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hrx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        code.rxSignal (w, ω_ch) m.1.1) := by
      have hsum :
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
              code.rxSignal (w, ω_ch) m.1.1) =
            fun ω_ch t ↦
              (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                ω_ch.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                  code.enc k'.1 (fun m' ↦ w m'.1) ω_ch.1 t) + ω_ch.2 t m.1.1 := by
        ext ω_ch t
        simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
      rw [hsum]
      refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
        Measurable.mul ?_ ?_) (by fun_prop)
      · fun_prop
      · exact ((measurable_pi_apply t).comp (code.measurable_enc k'.1 _)).comp measurable_fst
    exact ((code.measurable_dec m _).comp (hrx.prodMk measurable_fst))
      (measurableSet_singleton (w m)).compl
  have herrSet_full_meas :
      MeasurableSet
        {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) | ω.2 ∈ errSet ω.1} := by
    have heq :
        {ω : W × (ChannelRealization K n × (Fin n → Fin K → ℂ)) | ω.2 ∈ errSet ω.1} =
          ⋃ w : W, ({w} : Set W) ×ˢ errSet w := by
      ext ⟨w0, ω_ch⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦ (measurableSet_singleton w).prod (herrSet_meas w)
  let err : W → ℝ := fun w ↦ ν.real (errSet w)
  have herr_nn : ∀ w, 0 ≤ err w := fun _ ↦ measureReal_nonneg
  have herr_sum : (∑ w : W, (coopMsgMeasure L hL).real {w} * err w) = code.errorProb hL μ := by
    rw [code.errorProb_def, coopSampleMeasure_def]
    exact (measureReal_uniform_prod (coopMsgMeasure L hL) ν herrSet_full_meas).symm
  let embedBits : ∀ m : CoopMsgIdx K r, (Fin A → Bool) → Fin (L m) :=
    fun m b ↦ ⟨(bitsEquivPow2Clean A b).1, lt_of_lt_of_le (bitsEquivPow2Clean A b).2 (hLA m)⟩
  let embedV : V → W := fun v m ↦ embedBits m (v m.1.1 (ivaToMsgIdx m).2)
  let shiftW : W → V → W := fun u v m ↦ shiftFin (u m) (embedV v m)
  let avgE : Fin K → W → ℝ := fun k u ↦
    ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} * E_k k (shiftW u v)
  let avgErr : W → ℝ := fun u ↦
    ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} * err (shiftW u v)
  have hsum_v_one : ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} = 1 :=
    sum_measureReal_univ_eq_one _
  have hsum_u_E : ∀ k : Fin K,
      (∑ u : W, (coopMsgMeasure L hL).real {u} * avgE k u) ≤ (n : ℝ) * P := by
    intro k
    calc
      (∑ u : W, (coopMsgMeasure L hL).real {u} * avgE k u)
          = ∑ u : W, (Fintype.card W : ℝ)⁻¹ *
              ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
                E_k k (shiftW u v) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [coopMsgMeasure_singleton_real]
      _ = ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
            ∑ u : W, (Fintype.card W : ℝ)⁻¹ * E_k k (shiftW u v) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            ring
      _ = ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
            ∑ w : W, (coopMsgMeasure L hL).real {w} * E_k k w := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            congr 1
            have hshift := sum_shiftPi_f (embedV v) (fun w ↦ (Fintype.card W : ℝ)⁻¹ * E_k k w)
            refine hshift.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
            rw [coopMsgMeasure_singleton_real]
      _ ≤ ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} * ((n : ℝ) * P) :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hE_sum k) measureReal_nonneg
      _ = (n : ℝ) * P := by rw [← Finset.sum_mul, hsum_v_one, one_mul]
  have hsum_u_Err :
      (∑ u : W, (coopMsgMeasure L hL).real {u} * avgErr u) = code.errorProb hL μ := by
    calc
      (∑ u : W, (coopMsgMeasure L hL).real {u} * avgErr u)
          = ∑ u : W, (Fintype.card W : ℝ)⁻¹ *
              ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
                err (shiftW u v) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [coopMsgMeasure_singleton_real]
      _ = ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
            ∑ u : W, (Fintype.card W : ℝ)⁻¹ * err (shiftW u v) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            ring
      _ = ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
            ∑ w : W, (coopMsgMeasure L hL).real {w} * err w := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            congr 1
            have hshift := sum_shiftPi_f (embedV v) (fun w ↦ (Fintype.card W : ℝ)⁻¹ * err w)
            refine hshift.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
            rw [coopMsgMeasure_singleton_real]
      _ = code.errorProb hL μ := by rw [herr_sum, ← Finset.sum_mul, hsum_v_one, one_mul]
  have hu_ex := exists_good_markov_witness hK (coopMsgMeasure L hL) hP hε avgE avgErr
    (fun k u ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg measureReal_nonneg (hE_nn k _))
    (fun u ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg measureReal_nonneg (herr_nn _))
    (fun hn k u ↦ by subst hn; simp [E_k, avgE])
    hsum_u_E (hsum_u_Err.symm ▸ hErr)
  obtain ⟨u, hEu, hErru⟩ := hu_ex
  let locToCoop : ∀ {k : Fin K},
      (Fin K → {i : Fin (Nat.choose K r * 1) // i ∈ combinatorialFileAssignment K r 1 k} →
        Fin A → Bool) →
      (∀ m : {m : CoopMsgIdx K r // k ∈ m.1.2}, Fin (L m.1)) :=
    fun {_} loc m ↦
      have hp : (ivaToMsgIdx m.1).2 ∈ combinatorialFileAssignment K r 1 _ := by
        rw [mem_combinatorialFileAssignment_iff]
        dsimp [ivaToMsgIdx]
        rw [Equiv.symm_apply_apply]
        exact m.2
      shiftFin (u m.1) (embedBits m.1 (loc m.1.1.1 ⟨(ivaToMsgIdx m.1).2, hp⟩))
  have hloc_eq : ∀ (v : V) (k : Fin K),
      locToCoop (localIvas (combinatorialFileAssignment K r 1) v k) =
        fun m : {m : CoopMsgIdx K r // k ∈ m.1.2} ↦ shiftW u v m.1 := by
    intro v k
    funext m
    dsimp only [locToCoop]
    rw [localIvas_apply]
  let decodeBits : ∀ m : CoopMsgIdx K r, Fin (L m) → (Fin A → Bool) :=
    fun m y ↦
      let z := (shiftFin (u m)).symm y
      if hz : z.1 < 2 ^ A then (bitsEquivPow2Clean A).symm ⟨z.1, hz⟩ else fun _ ↦ false
  let c_sh : MapReduceShuffleCode K (Nat.choose K r * 1) A n (combinatorialFileAssignment K r 1) :=
    { enc := fun k loc H ↦ code.enc k (locToCoop loc) H
      measurable_enc := fun k _ ↦ code.measurable_enc k _
      dec := fun k p hp loc Y H ↦
        let m : CoopMsgIdx K r := msgIdxToIva ⟨k, ⟨p, hp⟩⟩
        let locM : ∀ m' : {m' : CoopMsgIdx K r // m.1.1 ∈ m'.1.2}, Fin (L m'.1) :=
          fun m' ↦ locToCoop loc m'
        decodeBits m (code.dec m locM Y H)
      measurable_dec := fun k p hp loc ↦ by
        let m : CoopMsgIdx K r := msgIdxToIva ⟨k, ⟨p, hp⟩⟩
        let locM : ∀ m' : {m' : CoopMsgIdx K r // m.1.1 ∈ m'.1.2}, Fin (L m'.1) :=
          fun m' ↦ locToCoop loc m'
        change Measurable (decodeBits m ∘ Function.uncurry (code.dec m locM))
        exact Measurable.of_discrete.comp (code.measurable_dec m locM) }
  have htx_eq : ∀ (v : V)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (k : Fin K),
      c_sh.txSignal (v, ω_ch) k = code.txSignal (shiftW u v, ω_ch) k := by
    intro v ω_ch k
    rw [MapReduceShuffleCode.txSignal_apply, CoopBlockCode.txSignal_apply]
    dsimp only [c_sh]
    rw [hloc_eq v k]
  have hrx_eq : ∀ (v : V)
      (ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ)) (k : Fin K),
      c_sh.rxSignal (v, ω_ch) k = code.rxSignal (shiftW u v, ω_ch) k := by
    intro v ω_ch k
    rw [MapReduceShuffleCode.rxSignal_apply, CoopBlockCode.rxSignal_apply]
    ext t
    rw [channelOutput_apply, channelOutput_apply]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [htx_eq v ω_ch k'.1]
  refine ⟨c_sh, ?_, ?_⟩
  · rw [MapReduceShuffleCode.satisfiesPower_iff]
    have hint_sh : ∀ (k : Fin K) (t : Fin n) (v : V),
        Integrable (fun ω_ch ↦ ‖c_sh.txSignal (v, ω_ch) k t‖ ^ 2) ν := by
      intro k t v
      have hfun : (fun ω_ch ↦ ‖c_sh.txSignal (v, ω_ch) k t‖ ^ 2) =
          fun ω_ch ↦ ‖code.txSignal (shiftW u v, ω_ch) k t‖ ^ 2 := by
        ext ω_ch
        exact congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (htx_eq v ω_ch k)
      rw [hfun]
      exact hint_full k t (shiftW u v)
    refine ⟨by positivity, fun k t ↦ ?_, fun k ↦ ?_⟩
    · rw [shuffleSampleMeasure_def]
      exact (integrable_uniform_prod_iff (ivaJointMeasure K (Nat.choose K r * 1) A)
        ivaJointMeasure_singleton_ne_zero ν (f := fun ω ↦ ‖c_sh.txSignal ω k t‖ ^ 2)
        fun v ↦ (hint_sh k t v).aestronglyMeasurable).mpr (hint_sh k t)
    · have hsum_k :
          (∑ t : Fin n, ∫ ω, ‖c_sh.txSignal ω k t‖ ^ 2
              ∂shuffleSampleMeasure K (Nat.choose K r * 1) A n μ) = avgE k u := by
        calc
          (∑ t : Fin n, ∫ ω, ‖c_sh.txSignal ω k t‖ ^ 2
              ∂shuffleSampleMeasure K (Nat.choose K r * 1) A n μ)
              = ∑ t : Fin n, ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
                  ∫ ω_ch, ‖c_sh.txSignal (v, ω_ch) k t‖ ^ 2 ∂ν := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [shuffleSampleMeasure_def]
                exact integral_uniform_prod (ivaJointMeasure K (Nat.choose K r * 1) A) ν
                  ((integrable_uniform_prod_iff (ivaJointMeasure K (Nat.choose K r * 1) A)
                    ivaJointMeasure_singleton_ne_zero ν (f := fun ω ↦ ‖c_sh.txSignal ω k t‖ ^ 2)
                    fun v ↦ (hint_sh k t v).aestronglyMeasurable).mpr (hint_sh k t))
          _ = ∑ v : V, (ivaJointMeasure K (Nat.choose K r * 1) A).real {v} *
                ∑ t : Fin n, ∫ ω_ch, ‖c_sh.txSignal (v, ω_ch) k t‖ ^ 2 ∂ν := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]
          _ = avgE k u := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                exact integral_congr_ae (Filter.Eventually.of_forall fun ω_ch ↦
                  congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (htx_eq v ω_ch k))
      rw [hsum_k]
      calc
        avgE k u ≤ 2 * (K : ℝ) * (n : ℝ) * P := hEu k
        _ = (n : ℝ) * (2 * (K : ℝ) * P) := by ring
  · refine le_trans ?_ hErru
    rw [c_sh.errorProb_def, shuffleSampleMeasure_def]
    have hset_meas :
        MeasurableSet
          {ω : V × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ (k : Fin K) (p : Fin (Nat.choose K r * 1))
              (hp : p ∉ combinatorialFileAssignment K r 1 k),
              c_sh.dec k p hp (localIvas (combinatorialFileAssignment K r 1) ω.1 k)
                (c_sh.rxSignal ω k) ω.2.1 ≠ ω.1 k p} := by
      have heq :
          {ω : V × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
            ∃ (k : Fin K) (p : Fin (Nat.choose K r * 1))
              (hp : p ∉ combinatorialFileAssignment K r 1 k),
              c_sh.dec k p hp (localIvas (combinatorialFileAssignment K r 1) ω.1 k)
                (c_sh.rxSignal ω k) ω.2.1 ≠ ω.1 k p} =
            ⋃ (v : V) (k : Fin K) (p : Fin (Nat.choose K r * 1))
              (hp : p ∉ combinatorialFileAssignment K r 1 k),
              ({v} : Set V) ×ˢ
                {ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                  c_sh.dec k p hp (localIvas (combinatorialFileAssignment K r 1) v k)
                    (c_sh.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p} := by
        ext ⟨v0, ω_ch⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, p, hp, hne⟩; exact ⟨v0, k, p, hp, rfl, hne⟩
        · rintro ⟨v, k, p, hp, rfl, hne⟩; exact ⟨k, p, hp, hne⟩
      rw [heq]
      refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦ ?_
      refine (measurableSet_singleton v).prod ?_
      have hrx_m : Measurable
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
            c_sh.rxSignal (v, ω_ch) k) := by
        have hsum :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦ c_sh.rxSignal (v, ω_ch) k) =
              fun ω_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ k},
                  ω_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                    c_sh.enc k'.1 (localIvas (combinatorialFileAssignment K r 1) v k'.1) ω_ch.1 t) +
                  ω_ch.2 t k := by
          ext ω_ch t
          simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
            MapReduceShuffleCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c_sh.measurable_enc k'.1 _)).comp measurable_fst
      exact ((c_sh.measurable_dec k p hp _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (v k p)).compl
    rw [measureReal_uniform_prod (ivaJointMeasure K (Nat.choose K r * 1) A) ν hset_meas]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    refine measureReal_mono ?_
    rintro ω_ch ⟨k, p, hp, hne⟩
    let m : CoopMsgIdx K r := msgIdxToIva ⟨k, ⟨p, hp⟩⟩
    refine ⟨m, ?_⟩
    intro hdec
    apply hne
    have hrx_m : c_sh.rxSignal (v, ω_ch) k = code.rxSignal (shiftW u v, ω_ch) m.1.1 :=
      hrx_eq v ω_ch k
    have hloc_m :
        locToCoop (localIvas (combinatorialFileAssignment K r 1) v k) =
          fun m' : {m' : CoopMsgIdx K r // m.1.1 ∈ m'.1.2} ↦ shiftW u v m'.1 :=
      hloc_eq v k
    have hm_dec :
        code.dec m (fun m' ↦ locToCoop (localIvas (combinatorialFileAssignment K r 1) v k) m')
            (c_sh.rxSignal (v, ω_ch) k) ω_ch.1 =
          shiftW u v m := by
      rw [hloc_m, hrx_m]
      exact hdec
    change decodeBits m (code.dec m
      (fun m' ↦ locToCoop (localIvas (combinatorialFileAssignment K r 1) v k) m')
      (c_sh.rxSignal (v, ω_ch) k) ω_ch.1) = v k p
    rw [hm_dec]
    dsimp only [decodeBits, shiftW]
    rw [(shiftFin (u m)).symm_apply_apply (embedV v m)]
    dsimp only [embedV, embedBits]
    have hlt : (bitsEquivPow2Clean A (v m.1.1 (ivaToMsgIdx m).2)).1 < 2 ^ A :=
      (bitsEquivPow2Clean A (v m.1.1 (ivaToMsgIdx m).2)).2
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨(bitsEquivPow2Clean A (v m.1.1 (ivaToMsgIdx m).2)).1, hlt⟩ : Fin (2 ^ A)) =
        bitsEquivPow2Clean A (v m.1.1 (ivaToMsgIdx m).2) := Fin.ext rfl
    rw [hfin, (bitsEquivPow2Clean A).symm_apply_apply]
    have hp_eq : (ivaToMsgIdx m).2 = p := by
      have hr := (coopMsgEquivMissingIva K r).right_inv ⟨k, ⟨p, hp⟩⟩
      have h1 := Sigma.ext_iff.mp hr
      exact congrArg Subtype.val (eq_of_heq h1.2)
    have hk_eq : m.1.1 = k := rfl
    rw [hk_eq, hp_eq]

end Papers.arxiv_2601_11844
