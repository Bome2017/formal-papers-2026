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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2601_11844.CoopChannelDefs
public import Papers.arxiv_2601_11844.IABlockMeasures
public import Papers.arxiv_2601_11844.IAConstellation

import Mathlib.Data.Fintype.BigOperators

/-!
# IA/ZF Block-Code Bridge from Single-Block DMCs to `CoopBlockCode`

Combines per-coordinate discrete memoryless channel codes `ChannelBlockCode` over
`iaDiscreteChannel` into a cooperative wireless MapReduce block code `CoopBlockCode` of
blocklength `l * iaBlockLen K η`, establishing exact measurability, uniform per-node power bounds,
exact blockwise channel input-output equivalence, and the union-bound error estimate in terms of
`avgBlockError`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix BigOperators

/-! ### 1. Construction of `iaCoopBlockCode` and Measurability -/

private lemma measurable_rxMatrixEval_inv_entry' {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) (i j : Fin (iaBlockLen K η)) :
    Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦
      (rxMatrixEval hK s₀ H k)⁻¹ i j := by
  have hdet : Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦
      (rxMatrixEval hK s₀ H k).det := by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul
      (Finset.measurable_prod _ fun r _ ↦ measurable_rxMatrixEval_entry hK s₀ k (σ r) r) _
  have hformula :
      (fun H : ChannelRealization K (iaBlockLen K η) ↦ (rxMatrixEval hK s₀ H k)⁻¹ i j) =
        fun H ↦ (rxMatrixEval hK s₀ H k).det⁻¹ *
          ((rxMatrixEval hK s₀ H k).updateRow j (Pi.single i 1)).det := by
    ext H
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  rw [hformula]
  refine hdet.inv.mul ?_
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul
    (Finset.measurable_prod _ fun r _ ↦ ?_) _
  by_cases hrj : σ r = j
  · subst hrj; simp [Matrix.updateRow_self]
  · simp_rw [Matrix.updateRow_ne hrj]; exact measurable_rxMatrixEval_entry hK s₀ k (σ r) r

private def iaLocalXSym {K η Q l : ℕ} (hK : 5 ≤ K) (d : ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (node : Fin K)
    (loc : ∀ m : {m : CoopMsgIdx K (halfLoad K) // node ∈ m.1.2}, Fin (iaMsgCard hK M_p m.1))
    (b : Fin l) : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ :=
  fun s α ↦
    if hs : node ∈ s.2.1.2 then
      let m : CoopMsgIdx K (halfLoad K) := s.toCoopMsg hK
      have hm : node ∈ m.1.2 := by rw [StreamIdx.toCoopMsg_val]; exact hs
      let p : CoordIdx K η := ⟨s, α⟩
      let w : Fin (M_p p) := (iaFiberEquiv hK M_p m (loc ⟨m, hm⟩)) ⟨p, rfl⟩
      gridPt Q d ((C_p p).encoder w b)
    else 0

private def iaGlobalXSym {K η Q l : ℕ} (hK : 5 ≤ K) (d : ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m))
    (b : Fin l) : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ :=
  fun s α ↦
    let m : CoopMsgIdx K (halfLoad K) := s.toCoopMsg hK
    let p : CoordIdx K η := ⟨s, α⟩
    let w : Fin (M_p p) := (iaFiberEquiv hK M_p m (msg m)) ⟨p, rfl⟩
    gridPt Q d ((C_p p).encoder w b)

private lemma iaLocalXSym_eq_iaGlobalXSym {K η Q l : ℕ} (hK : 5 ≤ K) (d : ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (node : Fin K)
    (msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m))
    (b : Fin l) (s : StreamIdx K) (hs : node ∈ s.2.1.2) (α : IntfEffIdx K s.1.1 → Fin η) :
    iaLocalXSym hK d M_p C_p node (fun m ↦ msg m.1) b s α =
      iaGlobalXSym hK d M_p C_p msg b s α := by
  simp [iaLocalXSym, iaGlobalXSym, hs]

private lemma iaSlotTx_local_eq_global {K η Q l : ℕ} (hK : 5 ≤ K) (d : ℝ)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (H_b : ChannelRealization K (iaBlockLen K η))
    (msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m))
    (u : Fin K) (b : Fin l) (t₀ : Fin (iaBlockLen K η)) :
    iaSlotTx s₀ H_b (iaLocalXSym hK d M_p C_p u (fun m ↦ msg m.1) b) u t₀ =
      iaSlotTx s₀ H_b (iaGlobalXSym hK d M_p C_p msg b) u t₀ := by
  simp only [iaSlotTx_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iaLocalXSym_eq_iaGlobalXSym hK d M_p C_p u msg b s.1 s.2 α]

private lemma knownAtRxTerm_local_eq_global {K η Q l : ℕ} (hK : 5 ≤ K) (d : ℝ)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (H_b : ChannelRealization K (iaBlockLen K η))
    (msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m))
    (k : Fin K) (b : Fin l) (t₀ : Fin (iaBlockLen K η)) :
    knownAtRxTerm s₀ H_b (iaLocalXSym hK d M_p C_p k (fun m ↦ msg m.1) b) k t₀ =
      knownAtRxTerm s₀ H_b (iaGlobalXSym hK d M_p C_p msg b) k t₀ := by
  simp only [knownAtRxTerm_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iaLocalXSym_eq_iaGlobalXSym hK d M_p C_p k msg b s.1 s.2 α]

private lemma rxColEquiv_congr_k {K η : ℕ} (hK : 5 ≤ K) {k₁ k₂ : Fin K} (hk : k₁ = k₂)
    (s : StreamIdx K) (hs₁ : s.2.1.1 = k₁) (hs₂ : s.2.1.1 = k₂)
    (α : IntfEffIdx K s.1.1 → Fin η) :
    rxColEquiv hK k₁ (Sum.inl ⟨⟨s, hs₁⟩, α⟩) = rxColEquiv hK k₂ (Sum.inl ⟨⟨s, hs₂⟩, α⟩) := by
  subst hk
  rfl

private def iaBlockDecSym {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q) (B_H δ d : ℝ)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (m : CoopMsgIdx K (halfLoad K))
    (loc : ∀ m' : {m' : CoopMsgIdx K (halfLoad K) // m.1.1 ∈ m'.1.2}, Fin (iaMsgCard hK M_p m'.1))
    (Y : Fin (l * iaBlockLen K η) → ℂ) (H : ChannelRealization K (l * iaBlockLen K η))
    (p : MsgFiber K η hK m) (b : Fin l) : Fin Q × Fin Q := by
  classical
  let H_b := blockSlice H b
  let Y_b := blockSlice Y b
  let k := m.1.1
  have hsk : p.1.1.2.1.1 = k := by
    have h1 := congrArg (fun x : CoopMsgIdx K (halfLoad K) ↦ x.1.1) p.2
    have h2 := congrArg Prod.fst (StreamIdx.toCoopMsg_val hK p.1.1)
    exact h2.symm.trans h1
  exact if goodFading K η hK s₀ B_H δ H_b then
    let xSym := iaLocalXSym hK d M_p C_p k loc b
    let res := (rxMatrixEval hK s₀ H_b k)⁻¹ *ᵥ (fun t₀ ↦ Y_b t₀ - knownAtRxTerm s₀ H_b xSym k t₀)
    let i := rxColEquiv hK k (Sum.inl ⟨⟨p.1.1, hsk⟩, p.1.2⟩)
    qDec Q hQ d (res i)
  else (⟨0, hQ⟩, ⟨0, hQ⟩)

/-- Cooperative wireless MapReduce block code of length `l * iaBlockLen K η` built from
per-coordinate DMC codes `C_p` via Cadambe–Jafar IA & ZF precoding. -/
def iaCoopBlockCode {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q) (B_H δ d : ℝ)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p)) :
    CoopBlockCode K (halfLoad K) (l * iaBlockLen K η) (iaMsgCard hK M_p) where
  enc u loc H t := by
    classical
    let bt := finProdFinEquiv.symm t
    let H_b := blockSlice H bt.1
    exact if goodFading K η hK s₀ B_H δ H_b then
      iaSlotTx s₀ H_b (iaLocalXSym hK d M_p C_p u loc bt.1) u bt.2
    else 0
  measurable_enc u loc := by
    classical
    refine measurable_pi_iff.mpr fun t ↦ ?_
    let bt := finProdFinEquiv.symm t
    have hHb : Measurable (fun H : ChannelRealization K (l * iaBlockLen K η) ↦ blockSlice H bt.1) :=
      measurable_blockSlice bt.1
    exact Measurable.ite ((measurableSet_goodFading K η hK s₀ B_H δ).preimage hHb)
      ((measurable_iaSlotTx s₀ (iaLocalXSym hK d M_p C_p u loc bt.1) u bt.2).comp hHb)
      measurable_const
  dec m loc Y H :=
    (iaFiberEquiv hK M_p m).symm fun p ↦
      (C_p p.1).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m loc Y H p)
  measurable_dec m loc := by
    classical
    have hm :
        Function.uncurry
            (fun Y H ↦ (iaFiberEquiv hK M_p m).symm fun p ↦
              (C_p p.1).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m loc Y H p)) =
          (iaFiberEquiv hK M_p m).symm ∘
            (fun (yh : (Fin (l * iaBlockLen K η) → ℂ) ×
                ChannelRealization K (l * iaBlockLen K η)) (p : MsgFiber K η hK m) ↦
              (C_p p.1).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m loc yh.1 yh.2 p)) := rfl
    rw [hm]
    refine Measurable.of_discrete.comp (Measurable.of_eval fun p ↦ ?_)
    refine Measurable.of_discrete.comp (Measurable.of_eval fun b ↦ ?_)
    let k := m.1.1
    have hsk : p.1.1.2.1.1 = k := by
      have h1 := congrArg (fun x : CoopMsgIdx K (halfLoad K) ↦ x.1.1) p.2
      have h2 := congrArg Prod.fst (StreamIdx.toCoopMsg_val hK p.1.1)
      exact h2.symm.trans h1
    let i := rxColEquiv hK k (Sum.inl ⟨⟨p.1.1, hsk⟩, p.1.2⟩)
    let xSym := iaLocalXSym hK d M_p C_p k loc b
    have hHb : Measurable (fun yh : (Fin (l * iaBlockLen K η) → ℂ) ×
        ChannelRealization K (l * iaBlockLen K η) ↦ blockSlice yh.2 b) :=
      (measurable_blockSlice b).comp measurable_snd
    have hYb : Measurable (fun yh : (Fin (l * iaBlockLen K η) → ℂ) ×
        ChannelRealization K (l * iaBlockLen K η) ↦ blockSlice yh.1 b) :=
      (measurable_blockSlice b).comp measurable_fst
    have hres : Measurable (fun yh : (Fin (l * iaBlockLen K η) → ℂ) ×
        ChannelRealization K (l * iaBlockLen K η) ↦
        ((rxMatrixEval hK s₀ (blockSlice yh.2 b) k)⁻¹ *ᵥ
          (fun t₀ ↦ blockSlice yh.1 b t₀ - knownAtRxTerm s₀ (blockSlice yh.2 b) xSym k t₀)) i) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun t₀ _ ↦ ?_
      have hinv := (measurable_rxMatrixEval_inv_entry' hK s₀ k i t₀).comp hHb
      have hsub := ((measurable_pi_apply t₀).comp hYb).sub
        ((measurable_knownAtRxTerm s₀ xSym k t₀).comp hHb)
      exact hinv.mul hsub
    have hfun : (fun yh : (Fin (l * iaBlockLen K η) → ℂ) ×
          ChannelRealization K (l * iaBlockLen K η) ↦
          iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m loc yh.1 yh.2 p b) =
        fun yh ↦ if blockSlice yh.2 b ∈ {H | goodFading K η hK s₀ B_H δ H} then
          qDec Q hQ d (((rxMatrixEval hK s₀ (blockSlice yh.2 b) k)⁻¹ *ᵥ
            (fun t₀ ↦ blockSlice yh.1 b t₀ -
              knownAtRxTerm s₀ (blockSlice yh.2 b) xSym k t₀)) i)
        else (⟨0, hQ⟩, ⟨0, hQ⟩) := rfl
    rw [hfun]
    exact Measurable.ite ((measurableSet_goodFading K η hK s₀ B_H δ).preimage hHb)
      ((measurable_qDec Q hQ d).comp hres) measurable_const

/-! ### 2. Uniform Per-Node Power Bound -/

/-- Pointwise norm bound on the transmitted signal of `iaCoopBlockCode`, holding everywhere on the
sample space and yielding `SatisfiesPower` whenever the squared bound is at most `P`. -/
theorem iaCoopBlockCode_norm_txSignal_le {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q)
    {B_H δ d : ℝ} (hBH : 0 ≤ B_H) (hd : 0 ≤ d)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (ω : (∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m)) ×
      ChannelRealization K (l * iaBlockLen K η) × (Fin (l * iaBlockLen K η) → Fin K → ℂ))
    (u : Fin K) (t : Fin (l * iaBlockLen K η)) :
    ‖(iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).txSignal ω u t‖ ≤
      iaSlotTxGainBound K η B_H * (Real.sqrt 2 * (Q : ℝ) * d) := by
  classical
  rw [CoopBlockCode.txSignal_apply]
  change ‖let bt := finProdFinEquiv.symm t; let H_b := blockSlice ω.2.1 bt.1;
      if goodFading K η hK s₀ B_H δ H_b then
        iaSlotTx s₀ H_b (iaLocalXSym hK d M_p C_p u (fun m ↦ ω.1 m.1) bt.1) u bt.2
      else 0‖ ≤ _
  set bt := finProdFinEquiv.symm t
  set H_b := blockSlice ω.2.1 bt.1
  have hBX : 0 ≤ Real.sqrt 2 * (Q : ℝ) * d := by positivity
  dsimp only [iaCoopBlockCode]
  split_ifs with hgood
  · refine norm_iaSlotTx_le hK hBH hBX hs₀ ((goodFading_iff K η hK s₀ B_H δ H_b).mp hgood).1
      (fun s α ↦ ?_) u bt.2
    dsimp only [iaLocalXSym]
    split_ifs
    · exact gridPt_norm_le hd _
    · simpa using hBX
  · rw [norm_zero]
    have hgain : 0 ≤ iaSlotTxGainBound K η B_H := by
      rw [iaSlotTxGainBound_def, zfWeightNormBound_def, iaPrecoderNormBound_def]
      positivity
    exact mul_nonneg hgain hBX

/-- `iaCoopBlockCode` satisfies average power `P` whenever the uniform pointwise transmit bound is
at most `P`. -/
theorem iaCoopBlockCode_satisfiesPower {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q)
    {B_H δ d P : ℝ} (hBH : 0 ≤ B_H) (hd : 0 ≤ d) (hP0 : 0 ≤ P)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    (M_p : CoordIdx K η → ℕ) (hM : ∀ p, 1 ≤ M_p p)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hBnd : (iaSlotTxGainBound K η B_H * (Real.sqrt 2 * (Q : ℝ) * d)) ^ 2 ≤ P) :
    (iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).SatisfiesPower (one_le_iaMsgCard hK hM) μ P := by
  let code := iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p
  let ν := coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
    (one_le_iaMsgCard hK hM) μ
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
      (one_le_iaMsgCard hK hM)
  have hmeas_tx : ∀ (u : Fin K) (t : Fin (l * iaBlockLen K η)),
      Measurable (fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) := fun u t ↦ by
    let f : (∀ m : {m : CoopMsgIdx K (halfLoad K) // u ∈ m.1.2}, Fin (iaMsgCard hK M_p m.1)) →
        ChannelRealization K (l * iaBlockLen K η) → ℂ :=
      fun loc H ↦ code.enc u loc H t
    have hloc_meas : ∀ loc, Measurable (f loc) := fun loc ↦
      (measurable_pi_apply t).comp (code.measurable_enc u loc)
    have hpi : Measurable (fun p : (∀ m, Fin (iaMsgCard hK M_p m)) ×
        ChannelRealization K (l * iaBlockLen K η) ↦ f (fun m ↦ p.1 m.1) p.2) := by
      have huniv :
          (fun p : (∀ m, Fin (iaMsgCard hK M_p m)) ×
              ChannelRealization K (l * iaBlockLen K η) ↦ f (fun m ↦ p.1 m.1) p.2) =
            fun p ↦ ∑ msg : (∀ m, Fin (iaMsgCard hK M_p m)),
              if p.1 = msg then f (fun m ↦ msg m.1) p.2 else 0 := by
        ext ⟨msg₀, H⟩
        simp
      rw [huniv]
      refine Finset.measurable_sum _ fun msg _ ↦ ?_
      exact Measurable.ite ((measurableSet_singleton msg).preimage measurable_fst)
        ((hloc_meas _).comp measurable_snd) measurable_const
    have hcomp :
        (fun ω : (∀ m, Fin (iaMsgCard hK M_p m)) ×
            ChannelRealization K (l * iaBlockLen K η) ×
            (Fin (l * iaBlockLen K η) → Fin K → ℂ) ↦
            ‖code.txSignal ω u t‖ ^ 2) =
          fun ω ↦ ‖f (fun m ↦ ω.1 m.1) ω.2.1‖ ^ 2 := by
      ext ω
      rw [CoopBlockCode.txSignal_apply]
    rw [hcomp]
    exact ((hpi.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm).pow_const 2
  have hpt : ∀ (u : Fin K) (t : Fin (l * iaBlockLen K η)) (ω),
      ‖code.txSignal ω u t‖ ^ 2 ≤ P := fun u t ω ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (iaCoopBlockCode_norm_txSignal_le hK hQ hBH hd hs₀ M_p C_p ω u t (δ := δ)) 2
    exact h1.trans hBnd
  rw [CoopBlockCode.satisfiesPower_iff]
  refine ⟨hP0, fun u t ↦ ?_, fun u ↦ ?_⟩
  · exact Integrable.of_bound (hmeas_tx u t).aestronglyMeasurable P
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt u t ω)
  · calc
      ∑ t : Fin (l * iaBlockLen K η), ∫ ω, ‖code.txSignal ω u t‖ ^ 2 ∂ν
          ≤ ∑ _t : Fin (l * iaBlockLen K η), ∫ _ω, P ∂ν := by
        refine Finset.sum_le_sum fun t _ ↦ integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const P)
          (Filter.Eventually.of_forall fun ω ↦ hpt u t ω)
      _ = ((l * iaBlockLen K η : ℕ) : ℝ) * P := by simp

/-! ### 3. Blockwise Channel Equivalence & Error Probability Union Bound -/

private lemma iaCoopBlockCode_decSym_eq_iaBlockOutput {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q)
    {B_H δ d : ℝ} (hδ : 0 < δ) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (M_p : CoordIdx K η → ℕ)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (ω : (∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m)) ×
      ChannelRealization K (l * iaBlockLen K η) × (Fin (l * iaBlockLen K η) → Fin K → ℂ))
    (p : CoordIdx K η) (b : Fin l) :
    let code := iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p
    let m := p.1.toCoopMsg hK
    let w_p : Fin (M_p p) := iaMsgSpaceEquiv hK M_p ω.1 p
    iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1
        ⟨p, rfl⟩ b =
      iaBlockOutput K η hK s₀ B_H δ Q hQ d p.1.2.1.1 (coordRxCol hK p) ((C_p p).encoder w_p b)
        (blockSlice ω.2.1 b) (blockSlice ω.2.2 b) := by
  classical
  dsimp only [iaBlockDecSym]
  set H_b := blockSlice ω.2.1 b
  set Z_b := blockSlice ω.2.2 b
  set k := p.1.2.1.1
  have hk_eq : (p.1.toCoopMsg hK).1.1 = k :=
    congrArg Prod.fst (StreamIdx.toCoopMsg_val hK p.1)
  split_ifs with hgood
  · rw [iaBlockOutput_of_good Q hQ d k (coordRxCol hK p) _ hgood Z_b]
    have hdet_ne : (rxMatrixEval hK s₀ H_b k).det ≠ 0 := by
      have hpos : 0 < ‖(rxMatrixEval hK s₀ H_b k).det‖ :=
        hδ.trans ((goodFading_iff K η hK s₀ B_H δ H_b).mp hgood |>.2 k)
      exact norm_pos_iff.mp hpos
    have hY :
        (fun t₀ : Fin (iaBlockLen K η) ↦
            blockSlice ((iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).rxSignal ω
              (p.1.toCoopMsg hK).1.1) b t₀ -
              knownAtRxTerm s₀ H_b
                (iaLocalXSym hK d M_p C_p (p.1.toCoopMsg hK).1.1 (fun m' ↦ ω.1 m'.1) b)
                (p.1.toCoopMsg hK).1.1 t₀) =
          (rxMatrixEval hK s₀ H_b k *ᵥ
              rxColumnInputVec hK k (iaGlobalXSym hK d M_p C_p ω.1 b)) +
            fun t₀ ↦ Z_b t₀ k := by
      ext t₀
      rw [blockSlice_apply, CoopBlockCode.rxSignal_apply, channelOutput_apply]
      have hsum_tx :
          (∑ u : {u : Fin K // u ≠ (p.1.toCoopMsg hK).1.1},
              ω.2.1 (finProdFinEquiv (b, t₀)) ⟨((p.1.toCoopMsg hK).1.1, u.1), u.2.symm⟩ *
                (iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).txSignal ω u.1
                  (finProdFinEquiv (b, t₀))) =
            ∑ u : {u : Fin K // u ≠ k},
              H_b t₀ ⟨(k, u.1), u.2.symm⟩ *
                iaSlotTx s₀ H_b (iaGlobalXSym hK d M_p C_p ω.1 b) u.1 t₀ := by
        rw [hk_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have htx : (iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).txSignal ω u.1
            (finProdFinEquiv (b, t₀)) =
            iaSlotTx s₀ H_b (iaGlobalXSym hK d M_p C_p ω.1 b) u.1 t₀ := by
          rw [CoopBlockCode.txSignal_apply]
          dsimp only [iaCoopBlockCode]
          rw [Equiv.symm_apply_apply]
          split_ifs with hg'
          · exact iaSlotTx_local_eq_global hK d s₀ M_p C_p H_b ω.1 u.1 b t₀
          · exact False.elim (hg' hgood)
        rw [htx, ← blockSlice_apply ω.2.1 b t₀]
      rw [hsum_tx, channelSum_eq_rxMatrixEval_mulVec hK s₀ H_b
        (iaGlobalXSym hK d M_p C_p ω.1 b) k t₀]
      have hknown :
          knownAtRxTerm s₀ H_b
              (iaLocalXSym hK d M_p C_p (p.1.toCoopMsg hK).1.1 (fun m' ↦ ω.1 m'.1) b)
              (p.1.toCoopMsg hK).1.1 t₀ =
            knownAtRxTerm s₀ H_b (iaGlobalXSym hK d M_p C_p ω.1 b) k t₀ := by
        rw [hk_eq]
        exact knownAtRxTerm_local_eq_global hK d s₀ M_p C_p H_b ω.1 k b t₀
      rw [hknown, hk_eq, Pi.add_apply, ← blockSlice_apply ω.2.2 b t₀]
      change _ + Z_b t₀ k - _ = _
      ring
    have hmul :
        (rxMatrixEval hK s₀ H_b (p.1.toCoopMsg hK).1.1)⁻¹ *ᵥ
            (fun t₀ ↦ blockSlice ((iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).rxSignal ω
                (p.1.toCoopMsg hK).1.1) b t₀ -
              knownAtRxTerm s₀ H_b
                (iaLocalXSym hK d M_p C_p (p.1.toCoopMsg hK).1.1 (fun m' ↦ ω.1 m'.1) b)
                (p.1.toCoopMsg hK).1.1 t₀) =
          rxColumnInputVec hK k (iaGlobalXSym hK d M_p C_p ω.1 b) +
            (rxMatrixEval hK s₀ H_b k)⁻¹ *ᵥ (fun t₀ ↦ Z_b t₀ k) := by
      rw [hY]
      have hM : (rxMatrixEval hK s₀ H_b (p.1.toCoopMsg hK).1.1) = rxMatrixEval hK s₀ H_b k := by
        rw [hk_eq]
      rw [hM, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Ne.isUnit hdet_ne), Matrix.one_mulVec]
    have hcoord :
        rxColumnInputVec hK k (iaGlobalXSym hK d M_p C_p ω.1 b) (coordRxCol hK p) =
          gridPt Q d ((C_p p).encoder (iaMsgSpaceEquiv hK M_p ω.1 p) b) := by
      rw [coordRxCol_def, rxColumnInputVec_apply, Equiv.symm_apply_apply]
      dsimp only [iaGlobalXSym]
      rw [← iaMsgSpaceEquiv_apply]
    have hEq_col :
        rxColEquiv hK (p.1.toCoopMsg hK).1.1
            (Sum.inl ⟨⟨p.1, (congrArg Prod.fst (StreamIdx.toCoopMsg_val hK p.1)).symm⟩, p.2⟩) =
          coordRxCol hK p := by
      rw [coordRxCol_def]
      exact rxColEquiv_congr_k hK hk_eq p.1 _ rfl p.2
    have hidx :
        ((rxMatrixEval hK s₀ H_b (p.1.toCoopMsg hK).1.1)⁻¹ *ᵥ
            (fun t₀ ↦ blockSlice ((iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).rxSignal ω
                (p.1.toCoopMsg hK).1.1) b t₀ -
              knownAtRxTerm s₀ H_b
                (iaLocalXSym hK d M_p C_p (p.1.toCoopMsg hK).1.1 (fun m' ↦ ω.1 m'.1) b)
                (p.1.toCoopMsg hK).1.1 t₀))
            (rxColEquiv hK (p.1.toCoopMsg hK).1.1
              (Sum.inl ⟨⟨p.1, (congrArg Prod.fst (StreamIdx.toCoopMsg_val hK p.1)).symm⟩, p.2⟩)) =
          gridPt Q d ((C_p p).encoder (iaMsgSpaceEquiv hK M_p ω.1 p) b) +
            ((rxMatrixEval hK s₀ H_b k)⁻¹ *ᵥ (fun t₀ ↦ Z_b t₀ k)) (coordRxCol hK p) := by
      rw [hmul, hEq_col, Pi.add_apply, hcoord]
    rw [hidx]
  · rw [iaBlockOutput_of_not_good Q hQ d k (coordRxCol hK p) _ hgood Z_b]

private lemma iaCoopBlockCode_coordError_eq_avgBlockError {K η Q l : ℕ} (hK : 5 ≤ K)
    (hQ : 1 ≤ Q) {B_H δ d : ℝ} (hδ : 0 < δ)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (M_p : CoordIdx K η → ℕ)
    (hM : ∀ p, 1 ≤ M_p p)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : CoordIdx K η) :
    (coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
        (one_le_iaMsgCard hK hM) μ).real
      {ω | (C_p p).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p (p.1.toCoopMsg hK)
          (fun m' ↦ ω.1 m'.1) ((iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).rxSignal ω
            (p.1.toCoopMsg hK).1.1) ω.2.1 ⟨p, rfl⟩) ≠
        iaMsgSpaceEquiv hK M_p ω.1 p} =
      avgBlockError (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ p.1.2.1.1 (coordRxCol hK p))
        (C_p p) := by
  let code := iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p
  let B := iaBlockLen K η
  let m := p.1.toCoopMsg hK
  let k := p.1.2.1.1
  let i := coordRxCol hK p
  let ν := coopSampleMeasure (l * B) (iaMsgCard hK M_p) (one_le_iaMsgCard hK hM) μ
  let ρ_w : Measure (Fin (M_p p)) :=
    (@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure
  have : IsProbabilityMeasure ρ_w := PMF.toMeasure.isProbabilityMeasure _
  let P_H := channelFadingMeasure K B μ
  have : IsProbabilityMeasure P_H := isProbabilityMeasure_channelFadingMeasure K B
  have : IsProbabilityMeasure (channelFadingMeasure K (l * B) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (l * B)
  let P_Z := channelNoiseMeasure K B
  let ν_blk : Measure (Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ)) :=
    Measure.pi fun _ : Fin l ↦ P_H.prod P_Z
  have hmp_w := measurePreserving_coordEval hK M_p hM p
  have hmp_fz := measurePreserving_blockFZ (K := K) (l := l) (B := B) (μ := μ)
  have hmp_joint : MeasurePreserving
      (fun ω : (∀ m', Fin (iaMsgCard hK M_p m')) ×
          ChannelRealization K (l * B) × (Fin (l * B) → Fin K → ℂ) ↦
        (iaMsgSpaceEquiv hK M_p ω.1 p, fun b : Fin l ↦ (blockSlice ω.2.1 b, blockSlice ω.2.2 b)))
      ν (ρ_w.prod ν_blk) := by
    have hp := hmp_w.prod hmp_fz
    dsimp only [ν]
    rw [coopSampleMeasure_def]
    exact hp
  let S : Set (Fin (M_p p) × (Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ))) :=
    {q | (C_p p).decoder (fun b ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i
      ((C_p p).encoder q.1 b) (q.2 b).1 (q.2 b).2) ≠ q.1}
  have hS_meas : MeasurableSet S := by
    let f : Fin (M_p p) × (Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ)) → Fin (M_p p) :=
      fun q ↦ (C_p p).decoder (fun b ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i
        ((C_p p).encoder q.1 b) (q.2 b).1 (q.2 b).2)
    have hf_slice : ∀ w : Fin (M_p p), Measurable
        (fun hz : Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ) ↦ f (w, hz)) := fun w ↦
      Measurable.of_discrete.comp (Measurable.of_eval fun b ↦
        (measurable_iaBlockOutput K η hK s₀ B_H δ Q hQ d k i ((C_p p).encoder w b)).comp
          (measurable_pi_apply b))
    have hf_meas : Measurable f := fun s hs ↦ by
      have hpre : f ⁻¹' s = ⋃ w : Fin (M_p p),
          ({w} : Set (Fin (M_p p))) ×ˢ ((fun hz ↦ f (w, hz)) ⁻¹' s) := by
        ext ⟨w, hz⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨w, rfl, h⟩, fun ⟨w', hw', h⟩ ↦ hw' ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun w ↦ (measurableSet_singleton w).prod (hf_slice w hs)
    exact (hf_meas.prodMk measurable_fst)
      (MeasurableSet.of_discrete (s := {x : Fin (M_p p) × Fin (M_p p) | x.1 ≠ x.2}))
  have hpre_eq :
      (fun ω : (∀ m', Fin (iaMsgCard hK M_p m')) ×
          ChannelRealization K (l * B) × (Fin (l * B) → Fin K → ℂ) ↦
        (iaMsgSpaceEquiv hK M_p ω.1 p,
          fun b : Fin l ↦ (blockSlice ω.2.1 b, blockSlice ω.2.2 b))) ⁻¹' S =
      {ω | (C_p p).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m
          (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ⟨p, rfl⟩) ≠
        iaMsgSpaceEquiv hK M_p ω.1 p} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    have hdec := iaCoopBlockCode_decSym_eq_iaBlockOutput hK hQ hδ s₀ M_p C_p ω p
      (B_H := B_H) (d := d)
    have hfun : (fun b : Fin l ↦ iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m
          (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ⟨p, rfl⟩ b) =
        fun b : Fin l ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i
          ((C_p p).encoder (iaMsgSpaceEquiv hK M_p ω.1 p) b)
          (blockSlice ω.2.1 b) (blockSlice ω.2.2 b) := funext fun b ↦ hdec b
    rw [← hfun]
    rfl
  have hmeas_real_eq :
      ν.real {ω | (C_p p).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m
            (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ⟨p, rfl⟩) ≠
          iaMsgSpaceEquiv hK M_p ω.1 p} =
        (ρ_w.prod ν_blk).real S := by
    rw [← hpre_eq, Measure.real, Measure.real,
      hmp_joint.measure_preimage hS_meas.nullMeasurableSet]
  have hprod_sum :
      (ρ_w.prod ν_blk).real S =
        ∑ w : Fin (M_p p), (M_p p : ℝ)⁻¹ * ν_blk.real {hz | (w, hz) ∈ S} := by
    let _ : Nonempty (Fin (M_p p)) := ⟨⟨0, hM p⟩⟩
    rw [Measure.real, Measure.prod_apply hS_meas, lintegral_fintype,
      ENNReal.toReal_sum fun w _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      mul_comm]
    rfl
  rw [show coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
      (one_le_iaMsgCard hK hM) μ = ν from rfl]
  rw [hmeas_real_eq, hprod_sum, avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  let g_w : (Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ)) → (Fin l → Fin Q × Fin Q) :=
    fun hz b ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i
      ((C_p p).encoder w b) (hz b).1 (hz b).2
  have hg_meas : Measurable g_w := Measurable.of_eval fun b ↦
    (measurable_iaBlockOutput K η hK s₀ B_H δ Q hQ d k i ((C_p p).encoder w b)).comp
      (measurable_pi_apply b)
  have hmap : ν_blk.map g_w =
      (dmcExtend l (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i)
        ((C_p p).encoder w)).toMeasure := by
    have hmap1 : ν_blk.map g_w = Measure.pi fun b : Fin l ↦
        (P_H.prod P_Z).map (fun hz₀ : ChannelRealization K B × (Fin B → Fin K → ℂ) ↦
          iaBlockOutput K η hK s₀ B_H δ Q hQ d k i ((C_p p).encoder w b) hz₀.1 hz₀.2) :=
      Measure.pi_map_pi fun b ↦
        (measurable_iaBlockOutput K η hK s₀ B_H δ Q hQ d k i ((C_p p).encoder w b)).aemeasurable
    have hmap2 : (fun b : Fin l ↦
          (P_H.prod P_Z).map (fun hz₀ : ChannelRealization K B × (Fin B → Fin K → ℂ) ↦
            iaBlockOutput K η hK s₀ B_H δ Q hQ d k i ((C_p p).encoder w b) hz₀.1 hz₀.2)) =
        fun b : Fin l ↦
          (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i ((C_p p).encoder w b)).toMeasure := by
      funext b
      exact (iaDiscreteChannel_toMeasure K η hK s₀ B_H δ Q hQ d μ k i ((C_p p).encoder w b)).symm
    rw [hmap1, hmap2, dmcExtend_toMeasure_eq_pi]
  have hset_dec :
      {hz : Fin l → ChannelRealization K B × (Fin B → Fin K → ℂ) | (w, hz) ∈ S} =
        g_w ⁻¹' {y : Fin l → Fin Q × Fin Q | (C_p p).decoder y ≠ w} := rfl
  have hdec_meas : MeasurableSet {y : Fin l → Fin Q × Fin Q | (C_p p).decoder y ≠ w} :=
    MeasurableSet.of_discrete
  rw [hset_dec, Measure.real, ← Measure.map_apply hg_meas hdec_meas, hmap,
    ← Set.Finite.coe_toFinset (Set.toFinite {y : Fin l → Fin Q × Fin Q | (C_p p).decoder y ≠ w}),
    ← sum_measure_singleton]
  have hsum_finset :
      (∑ y ∈ ({y : Fin l → Fin Q × Fin Q | (C_p p).decoder y ≠ w} : Set _).toFinset,
          (dmcExtend l (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ p.1.2.1.1 (coordRxCol hK p))
            ((C_p p).encoder w)).toMeasure {y}).toReal =
        codeWordError (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ p.1.2.1.1 (coordRxCol hK p))
          (C_p p) w := by
    rw [ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _, codeWordError_def, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  convert hsum_finset
  ext y
  simp

/-- Total decoding error probability of `iaCoopBlockCode` is bounded by the sum of the
single-coordinate average block error probabilities over all `CoordIdx K η`. -/
theorem iaCoopBlockCode_errorProb_le {K η Q l : ℕ} (hK : 5 ≤ K) (hQ : 1 ≤ Q)
    {B_H δ d : ℝ} (hδ : 0 < δ) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (M_p : CoordIdx K η → ℕ) (hM : ∀ p, 1 ≤ M_p p)
    (C_p : ∀ p : CoordIdx K η, ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) l (M_p p))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p).errorProb (one_le_iaMsgCard hK hM) μ ≤
      ∑ p : CoordIdx K η,
        avgBlockError (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ p.1.2.1.1 (coordRxCol hK p))
          (C_p p) := by
  let code := iaCoopBlockCode hK hQ B_H δ d s₀ M_p C_p
  let ν := coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
    (one_le_iaMsgCard hK hM) μ
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_coopSampleMeasure (l * iaBlockLen K η) (iaMsgCard hK M_p)
      (one_le_iaMsgCard hK hM)
  let E_p : CoordIdx K η → Set ((∀ m, Fin (iaMsgCard hK M_p m)) ×
      ChannelRealization K (l * iaBlockLen K η) × (Fin (l * iaBlockLen K η) → Fin K → ℂ)) :=
    fun p ↦ {ω | (C_p p).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p (p.1.toCoopMsg hK)
        (fun m' ↦ ω.1 m'.1) (code.rxSignal ω (p.1.toCoopMsg hK).1.1) ω.2.1 ⟨p, rfl⟩) ≠
      iaMsgSpaceEquiv hK M_p ω.1 p}
  have hsub :
      {ω | ∃ m : CoopMsgIdx K (halfLoad K),
          code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} ⊆
        ⋃ p ∈ (Finset.univ : Finset (CoordIdx K η)), E_p p := by
    rintro ω ⟨m, hm⟩
    have hne_eq :
        iaFiberEquiv hK M_p m (code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1) ≠
          iaFiberEquiv hK M_p m (ω.1 m) :=
      fun h ↦ hm ((iaFiberEquiv hK M_p m).injective h)
    have hne_fn : ∃ q : MsgFiber K η hK m,
        (C_p q.1).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m
          (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 q) ≠
          iaMsgSpaceEquiv hK M_p ω.1 q.1 := by
      by_contra hnone
      push Not at hnone
      apply hne_eq
      ext q
      have hdec : (iaFiberEquiv hK M_p m
          (code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1)) q =
          (C_p q.1).decoder (iaBlockDecSym hK hQ B_H δ d s₀ M_p C_p m
            (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 q) := by
        change (iaFiberEquiv hK M_p m ((iaFiberEquiv hK M_p m).symm _)) q = _
        rw [(iaFiberEquiv hK M_p m).apply_symm_apply]
      have hmsg : ((iaFiberEquiv hK M_p m (ω.1 m)) q : ℕ) =
          (iaMsgSpaceEquiv hK M_p ω.1 q.1 : ℕ) := by
        rcases q with ⟨q0, hq0⟩
        rw [iaMsgSpaceEquiv_apply]
        subst hq0
        rfl
      rw [hdec, hmsg]
      exact congrArg Fin.val (hnone q)
    obtain ⟨⟨q0, hq0⟩, hq_ne⟩ := hne_fn
    refine Set.mem_biUnion (Finset.mem_univ q0) ?_
    subst hq0
    exact hq_ne
  rw [CoopBlockCode.errorProb_def]
  calc
    ν.real {ω | ∃ m : CoopMsgIdx K (halfLoad K),
        code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m}
        ≤ ν.real (⋃ p ∈ (Finset.univ : Finset (CoordIdx K η)), E_p p) :=
      measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ p : CoordIdx K η, ν.real (E_p p) := measureReal_biUnion_finset_le _ _
    _ = ∑ p : CoordIdx K η,
          avgBlockError (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ p.1.2.1.1 (coordRxCol hK p))
            (C_p p) :=
      Finset.sum_congr rfl fun p _ ↦
        iaCoopBlockCode_coordError_eq_avgBlockError hK hQ hδ s₀ M_p hM C_p μ p

end Papers.arxiv_2601_11844
