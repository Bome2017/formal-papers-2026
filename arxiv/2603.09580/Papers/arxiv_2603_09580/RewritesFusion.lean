module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.Rewrites

/-!
# Full Spider Fusion Preservation of ZX-Flow (Theorem 4.9)

This module formalizes Theorem 4.9 (`thm:full-sp-fusion-pres`) of Aleks Kissinger and John van de
Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams"*
(`arXiv:2603.09580`):

- **Theorem 4.9 left-to-right** (`ZXDiagram.fullSpiderFusion_preserves_hasZXFlow_lr`): fusing any
  pair of spiders of the same colour connected by `k > 0` wires preserves `HasZXFlow` (with the
  odd-half-`π` parity correction when two non-Clifford phases sum to an odd multiple of `π/2`).
- **Theorem 4.9 right-to-left** (`ZXDiagram.fullSpiderFusion_preserves_hasZXFlow_rl`): unfusing
  preserves `HasZXFlow` whenever a Clifford spider is not unfused into two non-Clifford spiders.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 (Theorem 4.9) and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

private theorem not_isOddHalfPiMultiple_of_not_clifford {φ : ℝ} (h : ¬ IsCliffordPhase φ) :
    ¬ IsOddHalfPiMultiple φ :=
  fun hodd ↦ h ((isCliffordPhase_iff φ).mpr (.inr hodd))

/-! ### 4. Theorem 4.9 (`thm:full-sp-fusion-pres`): Full spider fusion -/

/-- Multiplying a semiweb with a `π`-defect at a non-Clifford spider `ν` by a semiweb with no
defect at `ν` preserves the `π`-defect at `ν`. -/
private theorem hasPiDefect_mul_of_no_defect {D : ZXDiagram.{u} n m}
    {w₁ w₂ : PauliOp D.Wire} (hsw₁ : D.IsPauliSemiweb w₁) (hsw₂ : D.IsPauliSemiweb w₂)
    {ν : D.Node} (hnc : D.IsNonCliffordSpider ν)
    (hpi₁ : D.HasPiDefect w₁ ν) (hno₂ : ¬ D.HasDefect w₂ ν) :
    D.HasPiDefect (w₁ * w₂) ν := by
  obtain ⟨hsp, hncPh⟩ := (D.isNonCliffordSpider_iff ν).mp hnc
  have hsw12 := hsw₁.mul hsw₂
  obtain ⟨hne, hpar1, hcl_or_no1⟩ := (D.hasPiDefect_iff_of_semiweb hsw₁ hsp).mp hpi₁
  have hno1 : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w₁ e := hcl_or_no1.resolve_left hncPh
  have hpar2 : D.CondParityAt ν w₂ := by
    by_contra hnot; exact hno₂ ((D.hasDefect_iff_of_semiweb hsw₂ hsp).mpr ⟨hne, .inl hnot⟩)
  have hno2 : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w₂ e := by
    rcases (D.condAllOrNothing_iff w₂).mp ((D.isPauliSemiweb_iff_conds w₂).mp hsw₂).2 ν hsp
      with hno | hfull
    · exact hno
    · exact (hno₂ ((D.hasDefect_iff_of_semiweb hsw₂ hsp).mpr
        ⟨hne, .inr ⟨hfull, hncPh⟩⟩)).elim
  have hp1 : D.parityBit ν w₁ = 1 := by
    have h0 : D.parityBit ν w₁ ≠ 0 := fun h0 ↦
      hpar1 ((D.condParityAt_iff_parityBit_eq_zero hsw₁ hsp).mpr h0)
    rcases zmod2_eq_zero_or_one (D.parityBit ν w₁) with h | h <;> simp_all
  have hp2 : D.parityBit ν w₂ = 0 := (D.condParityAt_iff_parityBit_eq_zero hsw₂ hsp).mp hpar2
  rw [D.hasPiDefect_iff_of_semiweb hsw12 hsp, D.condParityAt_iff_parityBit_eq_zero hsw12 hsp,
    D.parityBit_mul_of_semiweb hsw₁ hsw₂ hsp, hp1, hp2, add_zero]
  refine ⟨hne, by decide, .inr fun e he ↦ ?_⟩
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · have h1 := hno1 e he; have h2 := hno2 e he
    rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at h1 h2
    rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply,
      h1, h2, add_zero]
    simp
  · have h1 := hno1 e he; have h2 := hno2 e he
    rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at h1 h2
    rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply,
      h1, h2, add_zero]
    simp

/-- **Theorem 4.9 (`thm:full-sp-fusion-pres`, left-to-right)**: full spider fusion between any pair
of spiders of the same colour connected by `k > 0` wires preserves `HasZXFlow` from left to right.
When both phases are non-Clifford and their sum is an odd multiple of `π/2`, logical and flow
semiwebs carrying opposite-type support across the fused pair are multiplied by `f(ν_1)` prior to
restriction so that the resulting Clifford spider satisfies the odd-half-`π` parity condition. -/
theorem fullSpiderFusion_preserves_hasZXFlow_lr {D₁ D₂ : ZXDiagram.{u} n m}
    {p₁ q₁ p₂ q₂ k : ℕ} (hk : 0 < k) (col : SpiderColor) (α β : ℝ)
    {C : ZXDiagram.{u} (n + (q₁ + q₂)) (m + (p₁ + p₂))}
    (P₁ : PlugData D₁ C (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).ulift)
    (P₂ : PlugData D₂ C (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).ulift)
    (hflow : D₁.HasZXFlow) : D₂.HasZXFlow := by
  classical
  by_cases hcl : IsCliffordPhase α ∨ IsCliffordPhase β
  · exact (sp_ext_preserves_hasZXFlow hk col α β hcl P₁ P₂).mp hflow
  push Not at hcl
  obtain ⟨hncα, hncβ⟩ := hcl
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  by_cases hneB : (B.adjWires νB).Nonempty
  · obtain ⟨F, hFoc⟩ :=
      (D₁.hasFocusedZXFlow_iff).mp ((D₁.hasZXFlow_iff_hasFocusedZXFlow).mp hflow)
    obtain ⟨hFocZ, hFocX, hFocF⟩ := (F.isFocused_iff).mp hFoc
    have hspF : A.IsSpider νF :=
      (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspT : A.IsSpider νT :=
      (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspB : B.IsSpider νB :=
      (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspFu : (A.ulift.{0, u}).IsSpider (uliftN νF) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νF).mp hspF)
    have hspTu : (A.ulift.{0, u}).IsSpider (uliftN νT) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νT).mp hspT)
    have hspBu : (B.ulift.{0, u}).IsSpider (uliftN νB) :=
      ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff νB).mp hspB)
    have hneF : (A.adjWires νF).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    have hneT : (A.adjWires νT).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    let νF1 : D₁.Node := P₁.nodeEquiv (.inr (uliftN νF))
    let νT1 : D₁.Node := P₁.nodeEquiv (.inr (uliftN νT))
    let νB2 : D₂.Node := P₂.nodeEquiv (.inr (uliftN νB))
    have hspF1 : D₁.IsSpider νF1 := by
      rw [D₁.isSpider_iff, P₁.nodeType_inr]; exact ((A.ulift.{0, u}).isSpider_iff _).mp hspFu
    have hspT1 : D₁.IsSpider νT1 := by
      rw [D₁.isSpider_iff, P₁.nodeType_inr]; exact ((A.ulift.{0, u}).isSpider_iff _).mp hspTu
    have hncF1 : D₁.IsNonCliffordSpider νF1 := by
      rw [D₁.isNonCliffordSpider_iff, P₁.phase_inr]; exact ⟨hspF1, hncα⟩
    have hncT1 : D₁.IsNonCliffordSpider νT1 := by
      rw [D₁.isNonCliffordSpider_iff, P₁.phase_inr]; exact ⟨hspT1, hncβ⟩
    have hneFT1 : νT1 ≠ νF1 := fun h ↦ by
      have := congrArg ULift.down (Sum.inr.inj (P₁.nodeEquiv.injective h))
      exact Bool.false_ne_true this.symm
    have hnc_inl_iff : ∀ νC : C.Node,
        D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) ↔
          D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) := fun νC ↦ by
      simp only [isNonCliffordSpider_iff, isSpider_iff, P₁.nodeType_inl, P₂.nodeType_inl,
        P₁.phase_inl, P₂.phase_inl]
    have hrestrict_zero : ∀ {w : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w →
        D₁.CondParityAt νF1 w → D₁.CondParityAt νT1 w →
        ∃ (wB : PauliOp B.Wire) (o : ZMod 2),
          B.IsPauliSemiweb wB ∧
          B.boundarySymplectic wB = (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA w) ∧
          (∀ e : B.Wire, col.oppBit wB e = o) ∧
          (∑ e ∈ B.adjWires νB, col.sameBit wB e) = 0 ∧
          (D₁.HasDefect w νF1 ↔ o = 1) := by
      intro w hsw hparF hparT
      have hswAu := ((P₁.isPauliSemiweb_iff w).mp hsw).2
      have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
      obtain ⟨wB, o, hswB, hbd, hoA, hoB, hsum⟩ :=
        spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
      have hphF : A.phase νF = α := rfl
      have hphT : A.phase νT = β := rfl
      have hpF0 : (∑ e ∈ A.adjWires νF, col.sameBit (pullbackUlift.{u} (P₁.pullbackA w)) e) =
        0 := by
        have h1 : A.CondParityAt νF (pullbackUlift.{u} (P₁.pullbackA w)) :=
          (ulift_condParityAt_pullback.{u} (P₁.pullbackA w) νF).mpr
            ((P₁.condParityAt_inr_iff (uliftN νF) w).mp hparF)
        have h2 := (A.condParityAt_iff_parityBit_eq_zero hswA hspF).mp h1
        rw [parityBit_spider_eq_of_const_opp col (ν := νF) rfl hswA hneF (fun e _ ↦ hoA e),
          hphF,
          oddHalfPiBit_of_not_isOddHalfPiMultiple (not_isOddHalfPiMultiple_of_not_clifford hncα),
          mul_zero, add_zero] at h2
        exact h2
      have hpT0 : (∑ e ∈ A.adjWires νT, col.sameBit (pullbackUlift.{u} (P₁.pullbackA w)) e) =
        0 := by
        have h1 : A.CondParityAt νT (pullbackUlift.{u} (P₁.pullbackA w)) :=
          (ulift_condParityAt_pullback.{u} (P₁.pullbackA w) νT).mpr
            ((P₁.condParityAt_inr_iff (uliftN νT) w).mp hparT)
        have h2 := (A.condParityAt_iff_parityBit_eq_zero hswA hspT).mp h1
        rw [parityBit_spider_eq_of_const_opp col (ν := νT) rfl hswA hneT (fun e _ ↦ hoA e),
          hphT,
          oddHalfPiBit_of_not_isOddHalfPiMultiple (not_isOddHalfPiMultiple_of_not_clifford hncβ),
          mul_zero, add_zero] at h2
        exact h2
      have hdefF : D₁.HasDefect w νF1 ↔ o = 1 := by
        have h1 : D₁.HasDefect w νF1 ↔
            A.HasDefect (pullbackUlift.{u} (P₁.pullbackA w)) νF :=
          (P₁.hasDefect_inr_iff hsw (uliftN νF)).trans
            (ulift_hasDefect_pullback.{u} hswAu νF).symm
        rw [h1, (nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hncα hswA hneF
          (fun e _ ↦ hoA e)).1, hpF0]
        simp
      refine ⟨wB, o, hswB, hbd.trans (boundarySymplectic_pullbackUlift.{u} _), hoB, ?_, hdefF⟩
      rw [hsum, hpF0, hpT0, add_zero]
    have hFflow_rest : ∃ wB : PauliOp B.Wire,
        B.IsPauliSemiweb wB ∧
        B.boundarySymplectic wB =
          (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA (F.flow νF1)) ∧
        (∀ e : B.Wire, col.oppBit wB e = 0) ∧
        (∑ e ∈ B.adjWires νB, col.sameBit wB e) = 1 := by
      have hsw := F.flow_semiweb νF1 hncF1
      have hswAu := ((P₁.isPauliSemiweb_iff _).mp hsw).2
      have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
      obtain ⟨wB, o, hswB, hbd, hoA, hoB, hsum⟩ :=
        spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
      have hpiA : A.HasPiDefect (pullbackUlift.{u} (P₁.pullbackA (F.flow νF1))) νF :=
        (ulift_hasPiDefect_pullback.{u} hswAu hspF).mpr
          ((P₁.hasPiDefect_inr_iff hsw hspFu).mp (F.flow_piDefect νF1 hncF1))
      obtain ⟨hsF1, ho0⟩ :=
        (nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hncα hswA
          hneF (fun e _ ↦ hoA e)).2.mp hpiA
      have hparT : A.CondParityAt νT (pullbackUlift.{u} (P₁.pullbackA (F.flow νF1))) :=
        (ulift_condParityAt_pullback.{u} (P₁.pullbackA (F.flow νF1)) νT).mpr
          ((P₁.condParityAt_inr_iff (uliftN νT) (F.flow νF1)).mp
            (hFocF νF1 hncF1 νT1 hspT1 hneFT1))
      have hphT : A.phase νT = β := rfl
      have hsT0 : (∑ e ∈ A.adjWires νT,
          col.sameBit (pullbackUlift.{u} (P₁.pullbackA (F.flow νF1))) e) = 0 := by
        have h2 := (A.condParityAt_iff_parityBit_eq_zero hswA hspT).mp hparT
        rw [parityBit_spider_eq_of_const_opp col (ν := νT) rfl hswA hneT (fun e _ ↦ hoA e),
          hphT,
          oddHalfPiBit_of_not_isOddHalfPiMultiple (not_isOddHalfPiMultiple_of_not_clifford hncβ),
          mul_zero, add_zero] at h2
        exact h2
      refine ⟨wB, hswB, hbd.trans (boundarySymplectic_pullbackUlift.{u} _),
        fun e ↦ (hoB e).trans ho0, ?_⟩
      rw [hsum, hsF1, hsT0, add_zero]
    by_cases hclSum : IsCliffordPhase (α + β)
    · -- `α + β` is Clifford: `νB2` is Clifford, so all non-Clifford spiders of `D₂` are in `C`.
      have hnc2 : ∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
          ∃ νC : C.Node, P₂.nodeEquiv (.inl νC) = ν ∧ C.IsSpider νC := by
        intro ν hnc
        rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc ⊢
        cases hz : P₂.nodeEquiv.symm ν with
        | inr νBu =>
          rw [hz, D₂.isNonCliffordSpider_iff, P₂.phase_inr] at hnc
          exact (hnc.2 hclSum).elim
        | inl νC =>
          rw [hz] at hnc
          refine ⟨νC, rfl, ?_⟩
          rw [C.isSpider_iff]
          have := ((D₂.isNonCliffordSpider_iff _).mp hnc).1
          rwa [D₂.isSpider_iff, P₂.nodeType_inl] at this
      obtain ⟨wBF, hswBF, hbdBF, hoBF, hsumBF⟩ := hFflow_rest
      -- Unified transfer for `w` satisfying `CondParityAt νF1 w ∧ CondParityAt νT1 w`:
      -- when `IsOddHalfPiMultiple (α + β)` and `o = 1`, multiply by `F.flow νF1` before
      -- restricting!
      have hliftCl : ∀ {w : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w →
          D₁.CondParityAt νF1 w → D₁.CondParityAt νT1 w →
          ∃ w₂ : PauliOp D₂.Wire,
            D₂.IsPauliSemiweb w₂ ∧
            (∀ i, w₂.symplecticVec (D₂.inputs i) = w.symplecticVec (D₁.inputs i)) ∧
            (∀ νC : C.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inl νC)) →
              D₁.HasDefect w (P₁.nodeEquiv (.inl νC)) ∨
                (D₁.HasDefect w νF1 ∧
                  D₁.HasDefect (F.flow νF1) (P₁.nodeEquiv (.inl νC)))) ∧
            (∀ νC : C.Node, D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) →
              D₁.HasPiDefect w (P₁.nodeEquiv (.inl νC)) →
              (D₁.HasDefect w νF1 →
                ¬ D₁.HasDefect (F.flow νF1) (P₁.nodeEquiv (.inl νC))) →
              D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl νC))) ∧
            ¬ D₂.HasDefect w₂ νB2 := by
        intro w hsw hparF hparT
        obtain ⟨wB, o, hswB, hbd, hoB, hsum0, hdefF⟩ := hrestrict_zero hsw hparF hparT
        by_cases hcorr : IsOddHalfPiMultiple (α + β) ∧ o = 1
        · obtain ⟨hoddSum, ho1⟩ := hcorr
          have hdF1 : D₁.HasDefect w νF1 := hdefF.mpr ho1
          let w1' := w * F.flow νF1
          let wB' := wB * wBF
          have hsw1' := hsw.mul (F.flow_semiweb νF1 hncF1)
          have hswB' := hswB.mul hswBF
          have hbd' : (B.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wB') =
              (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA w1') := by
            rw [boundarySymplectic_pushforwardUlift]
            funext s
            have h1 := congrFun hbd s; have h2 := congrFun hbdBF s
            cases s with
            | inl i =>
              rw [B.boundarySymplectic_inl, (A.ulift.{0, u}).boundarySymplectic_inl] at h1 h2 ⊢
              rw [P₁.symplecticVec_pullbackA] at h1 h2 ⊢
              have h1x := congrArg Prod.fst h1; have h1z := congrArg Prod.snd h1
              have h2x := congrArg Prod.fst h2; have h2z := congrArg Prod.snd h2
              simp only [PauliOp.symplecticVec_apply] at h1x h1z h2x h2z
              ext
              · simp only [wB', w1', PauliOp.symplecticVec_apply, PauliOp.xVec_mul, Pi.add_apply]
                exact congrArg₂ (· + ·) h1x h2x
              · simp only [wB', w1', PauliOp.symplecticVec_apply, PauliOp.zVec_mul, Pi.add_apply]
                exact congrArg₂ (· + ·) h1z h2z
            | inr j =>
              rw [B.boundarySymplectic_inr, (A.ulift.{0, u}).boundarySymplectic_inr] at h1 h2 ⊢
              rw [P₁.symplecticVec_pullbackA] at h1 h2 ⊢
              have h1x := congrArg Prod.fst h1; have h1z := congrArg Prod.snd h1
              have h2x := congrArg Prod.fst h2; have h2z := congrArg Prod.snd h2
              simp only [PauliOp.symplecticVec_apply] at h1x h1z h2x h2z
              ext
              · simp only [wB', w1', PauliOp.symplecticVec_apply, PauliOp.xVec_mul, Pi.add_apply]
                exact congrArg₂ (· + ·) h1x h2x
              · simp only [wB', w1', PauliOp.symplecticVec_apply, PauliOp.zVec_mul, Pi.add_apply]
                exact congrArg₂ (· + ·) h1z h2z
          obtain ⟨w₂, hsw₂, _, hI, _, hDC, hPiC, hDB, _⟩ :=
            P₁.transfer_semiweb_of_sub P₂ hsw1'
              (ulift_isPauliSemiweb_pushforward.{u} hswB') hbd'
          refine ⟨w₂, hsw₂, fun i ↦ ?_, fun νC hd2 ↦ ?_,
            fun νC hncC hpiC hnoFC ↦ ?_, ?_⟩
          · rw [hI i]
            have hnoI := (D₁.noInputSupport_iff _).mp (F.flow_noInput νF1 hncF1) i
            have hx0 := congrArg Prod.fst hnoI; have hz0 := congrArg Prod.snd hnoI
            simp only [PauliOp.symplecticVec_apply, Prod.fst_zero, Prod.snd_zero] at hx0 hz0
            ext
            · simp only [PauliOp.symplecticVec_apply, PauliOp.xVec_mul, Pi.add_apply, hx0,
                add_zero]
            · simp only [PauliOp.symplecticVec_apply, PauliOp.zVec_mul, Pi.add_apply, hz0,
                add_zero]
          · rcases hasDefect_mul_imp ((hDC νC).mp hd2) with hd | hdF
            · exact .inl hd
            · exact .inr ⟨hdF1, hdF⟩
          · have hspC : C.IsSpider νC := by
              rw [C.isSpider_iff]
              have := ((D₁.isNonCliffordSpider_iff _).mp hncC).1
              rwa [D₁.isSpider_iff, P₁.nodeType_inl] at this
            rw [hPiC νC hspC]
            exact hasPiDefect_mul_of_no_defect hsw (F.flow_semiweb νF1 hncF1) hncC hpiC
              (hnoFC hdF1)
          · have hdefB : D₂.HasDefect w₂ νB2 ↔ B.HasDefect wB' νB :=
              (hDB (uliftN νB)).trans (ulift_hasDefect_pushforward.{u} hswB' νB)
            rw [hdefB, B.hasDefect_iff_of_semiweb hswB' hspB,
              B.condParityAt_iff_parityBit_eq_zero hswB' hspB]
            have hoB' : ∀ e : B.Wire, col.oppBit wB' e = 1 := fun e ↦ by
              have h1 := hoB e; have h2 := hoBF e
              cases col with
              | Z =>
                change wB.xVec e = o at h1; change wBF.xVec e = 0 at h2
                change (wB * wBF).xVec e = 1
                rw [PauliOp.xVec_mul, Pi.add_apply, h1, ho1, h2, add_zero]
              | X =>
                change wB.zVec e = o at h1; change wBF.zVec e = 0 at h2
                change (wB * wBF).zVec e = 1
                rw [PauliOp.zVec_mul, Pi.add_apply, h1, ho1, h2, add_zero]
            have hsumB' : (∑ e ∈ B.adjWires νB, col.sameBit wB' e) = 1 := by
              have hpt : ∀ e, col.sameBit wB' e = col.sameBit wB e + col.sameBit wBF e :=
                fun e ↦ by
                cases col with
                | Z => exact congrFun (PauliOp.zVec_mul wB wBF) e
                | X => exact congrFun (PauliOp.xVec_mul wB wBF) e
              simp_rw [hpt, Finset.sum_add_distrib]
              rw [hsum0, hsumBF, zero_add]
            have hpB' := parityBit_spider_eq_of_const_opp col (ν := νB) rfl hswB' hneB
              (fun e _ ↦ hoB' e)
            have hphB : B.phase νB = α + β := rfl
            have hzero : B.parityBit νB wB' = 0 := by
              rw [hpB', hphB, hsumB', oddHalfPiBit_of_isOddHalfPiMultiple hoddSum, one_mul]
              decide
            rw [hphB, hzero]
            simp [hclSum]
        · have hbd' : (B.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wB) =
              (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA w) := by
            rw [boundarySymplectic_pushforwardUlift]; exact hbd
          obtain ⟨w₂, hsw₂, _, hI, _, hDC, hPiC, hDB, _⟩ :=
            P₁.transfer_semiweb_of_sub P₂ hsw (ulift_isPauliSemiweb_pushforward.{u} hswB) hbd'
          refine ⟨w₂, hsw₂, hI, fun νC hd2 ↦ .inl ((hDC νC).mp hd2),
            fun νC hncC hpiC _ ↦ ?_, ?_⟩
          · have hspC : C.IsSpider νC := by
              rw [C.isSpider_iff]
              have := ((D₁.isNonCliffordSpider_iff _).mp hncC).1
              rwa [D₁.isSpider_iff, P₁.nodeType_inl] at this
            rwa [hPiC νC hspC]
          · have hdefB : D₂.HasDefect w₂ νB2 ↔ B.HasDefect wB νB :=
              (hDB (uliftN νB)).trans (ulift_hasDefect_pushforward.{u} hswB νB)
            rw [hdefB, B.hasDefect_iff_of_semiweb hswB hspB,
              B.condParityAt_iff_parityBit_eq_zero hswB hspB]
            have hpB := parityBit_spider_eq_of_const_opp col (ν := νB) rfl hswB hneB
              (fun e _ ↦ hoB e)
            have hphB : B.phase νB = α + β := rfl
            have hzero : B.parityBit νB wB = 0 := by
              rw [hpB, hphB, hsum0, zero_add]
              by_cases hodd : IsOddHalfPiMultiple (α + β)
              · have ho0 : o = 0 := by
                  rcases zmod2_eq_zero_or_one o with rfl | rfl
                  · rfl
                  · exact (hcorr ⟨hodd, rfl⟩).elim
                rw [ho0, zero_mul]
              · rw [oddHalfPiBit_of_not_isOddHalfPiMultiple hodd, mul_zero]
            simp [hphB, hclSum, hzero]
      choose lZ' hlZ' using fun i ↦
        hliftCl (F.lZ_semiweb i) (hFocZ i νF1 hspF1) (hFocZ i νT1 hspT1)
      choose lX' hlX' using fun i ↦
        hliftCl (F.lX_semiweb i) (hFocX i νF1 hspF1) (hFocX i νT1 hspT1)
      let le' : D₂.Node → D₂.Node → Prop := fun a b ↦
        ∃ νa νb : C.Node, P₂.nodeEquiv (.inl νa) = a ∧ P₂.nodeEquiv (.inl νb) = b ∧
          F.le (P₁.nodeEquiv (.inl νa)) (P₁.nodeEquiv (.inl νb))
      have hflow_ex : ∀ ν : D₂.Node, ∃ w₂ : PauliOp D₂.Wire,
          D₂.IsNonCliffordSpider ν →
            D₂.IsPauliSemiweb w₂ ∧
            D₂.noInputSupport w₂ ∧
            D₂.HasPiDefect w₂ ν ∧
            ∀ ν', D₂.HasDefect w₂ ν' → D₂.IsNonCliffordSpider ν' ∧ le' ν ν' := by
        intro ν
        by_cases hnc : D₂.IsNonCliffordSpider ν
        · obtain ⟨νC, hEq, _⟩ := hnc2 ν hnc
          have hnc1 : D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) :=
            (hnc_inl_iff νC).mpr (hEq.symm ▸ hnc)
          have hneF : νF1 ≠ P₁.nodeEquiv (.inl νC) := fun h ↦ by
            nomatch P₁.nodeEquiv.injective h
          have hneT : νT1 ≠ P₁.nodeEquiv (.inl νC) := fun h ↦ by
            nomatch P₁.nodeEquiv.injective h
          obtain ⟨w₂, hsw₂, hI, hDC, hPiC, hnoB⟩ := hliftCl (F.flow_semiweb _ hnc1)
            (hFocF _ hnc1 νF1 hspF1 hneF) (hFocF _ hnc1 νT1 hspT1 hneT)
          refine ⟨w₂, fun _ ↦ ⟨hsw₂, ?_, ?_, ?_⟩⟩
          · rw [D₂.noInputSupport_iff]; intro i
            rw [hI i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ hnc1) i
          · rw [← hEq]
            refine hPiC νC hnc1 (F.flow_piDefect _ hnc1) fun hdF1 hdFC ↦ ?_
            have hle1 : F.le (P₁.nodeEquiv (.inl νC)) νF1 :=
              (F.flow_defects _ hnc1 νF1 hdF1).2
            have hle2 : F.le νF1 (P₁.nodeEquiv (.inl νC)) :=
              (F.flow_defects νF1 hncF1 _ hdFC).2
            exact hneF (F.le_antisymm _ _ hncF1 hnc1 hle2 hle1)
          · intro ν' hd'
            rw [← P₂.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
            cases hz : P₂.nodeEquiv.symm ν' with
            | inr νBu =>
              rcases νBu with ⟨u⟩
              have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu
              rw [hz] at hd'; exact (hnoB hd').elim
            | inl νC' =>
              rw [hz] at hd'
              rcases hDC νC' hd' with hd1 | ⟨hdF1, hdFC'⟩
              · obtain ⟨hnc1', hle⟩ := F.flow_defects _ hnc1 _ hd1
                exact ⟨(hnc_inl_iff νC').mp hnc1', νC, νC', hEq, rfl, hle⟩
              · obtain ⟨_, hle1⟩ := F.flow_defects _ hnc1 νF1 hdF1
                obtain ⟨hnc1', hle2⟩ := F.flow_defects νF1 hncF1 _ hdFC'
                exact ⟨(hnc_inl_iff νC').mp hnc1', νC, νC', hEq, rfl,
                  F.le_trans _ _ _ hnc1 hncF1 hnc1' hle1 hle2⟩
        · exact ⟨1, fun h ↦ (hnc h).elim⟩
      choose flow' hflow' using hflow_ex
      rw [D₂.hasZXFlow_iff]
      refine ⟨{
        le := le'
        le_refl := fun ν hnc ↦ by
          obtain ⟨νC, hEq, _⟩ := hnc2 ν hnc
          exact ⟨νC, νC, hEq, hEq, F.le_refl _ ((hnc_inl_iff νC).mpr (hEq.symm ▸ hnc))⟩
        le_trans := fun a b d ha hb hd ⟨νa, νb, ha', hb', h1⟩
            ⟨νb', νd, hb'', hd', h2⟩ ↦ by
          have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
          subst hbb
          exact ⟨νa, νd, ha', hd', F.le_trans _ _ _
            ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
            ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb))
            ((hnc_inl_iff νd).mpr (hd'.symm ▸ hd)) h1 h2⟩
        le_antisymm := fun a b ha hb ⟨νa, νb, ha', hb', h1⟩
            ⟨νb', νa', hb'', ha'', h2⟩ ↦ by
          have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
          have haa : νa = νa' := Sum.inl.inj (P₂.nodeEquiv.injective (ha'.trans ha''.symm))
          subst hbb; subst haa
          have hEq := F.le_antisymm _ _
            ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
            ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb)) h1 h2
          have hνEq : νa = νb := Sum.inl.inj (P₁.nodeEquiv.injective hEq)
          rw [← ha', ← hb', hνEq]
        lZ := lZ'
        lX := lX'
        flow := flow'
        lZ_semiweb := fun i ↦ (hlZ' i).1
        lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
          rw [(hlZ' i).2.1 i']; exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
        lZ_defects := fun i ν hd ↦ by
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νBu =>
            rcases νBu with ⟨u⟩
            have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu
            rw [hz] at hd; exact ((hlZ' i).2.2.2.2 hd).elim
          | inl νC =>
            rw [hz] at hd
            rcases (hlZ' i).2.2.1 νC hd with h1 | ⟨_, h2⟩
            · exact (hnc_inl_iff νC).mp (F.lZ_defects i _ h1)
            · exact (hnc_inl_iff νC).mp (F.flow_defects νF1 hncF1 _ h2).1
        lX_semiweb := fun i ↦ (hlX' i).1
        lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
          rw [(hlX' i).2.1 i']; exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
        lX_defects := fun i ν hd ↦ by
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νBu =>
            rcases νBu with ⟨u⟩
            have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu
            rw [hz] at hd; exact ((hlX' i).2.2.2.2 hd).elim
          | inl νC =>
            rw [hz] at hd
            rcases (hlX' i).2.2.1 νC hd with h1 | ⟨_, h2⟩
            · exact (hnc_inl_iff νC).mp (F.lX_defects i _ h1)
            · exact (hnc_inl_iff νC).mp (F.flow_defects νF1 hncF1 _ h2).1
        flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
        flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
        flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
        flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
      }⟩
    · -- `α + β` is non-Clifford: map `νB2` to `νF1` and restrict `F.flow νF1`.
      have hncB2 : D₂.IsNonCliffordSpider νB2 := by
        rw [D₂.isNonCliffordSpider_iff, D₂.isSpider_iff, P₂.nodeType_inr, P₂.phase_inr]
        exact ⟨(B.isSpider_iff νB).mp hspB, hclSum⟩
      let mapBack : D₂.Node → D₁.Node := fun ν ↦
        match P₂.nodeEquiv.symm ν with
        | .inl νC => P₁.nodeEquiv (.inl νC)
        | .inr _ => νF1
      have hmapBack_inl : ∀ νC : C.Node,
          mapBack (P₂.nodeEquiv (.inl νC)) = P₁.nodeEquiv (.inl νC) :=
        fun νC ↦ by simp [mapBack]
      have hmapBack_b : mapBack νB2 = νF1 := by simp [mapBack, νB2]
      have hmapBack_nc : ∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
          D₁.IsNonCliffordSpider (mapBack ν) := by
        intro ν hnc
        rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc ⊢
        cases hz : P₂.nodeEquiv.symm ν with
        | inl νC => rw [hz] at hnc; rw [hmapBack_inl]; exact (hnc_inl_iff νC).mpr hnc
        | inr νBu =>
          have hν : νBu = uliftN νB := by
            rcases νBu with ⟨u⟩
            exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
          subst hν; rw [hmapBack_b]; exact hncF1
      have hmapBack_inj : ∀ ν₁ ν₂ : D₂.Node,
          mapBack ν₁ = mapBack ν₂ → ν₁ = ν₂ := by
        intro ν₁ ν₂ heq
        rw [← P₂.nodeEquiv.apply_symm_apply ν₁] at heq ⊢
        rw [← P₂.nodeEquiv.apply_symm_apply ν₂] at heq ⊢
        cases hz1 : P₂.nodeEquiv.symm ν₁ with
        | inl νC1 =>
          rw [hz1, hmapBack_inl] at heq
          cases hz2 : P₂.nodeEquiv.symm ν₂ with
          | inl νC2 =>
            rw [hz2, hmapBack_inl] at heq
            have hEq := Sum.inl.inj (P₁.nodeEquiv.injective heq); subst hEq; rfl
          | inr νBu2 =>
            have hν : νBu2 = uliftN νB := by
              rcases νBu2 with ⟨u⟩
              exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
            subst hν; rw [hz2, hmapBack_b] at heq; nomatch P₁.nodeEquiv.injective heq
        | inr νBu1 =>
          have hν1 : νBu1 = uliftN νB := by
            rcases νBu1 with ⟨u1⟩
            exact congrArg ULift.up (Subsingleton.elim (α := Unit) u1 ())
          subst hν1; rw [hz1, hmapBack_b] at heq
          cases hz2 : P₂.nodeEquiv.symm ν₂ with
          | inl νC2 => rw [hz2, hmapBack_inl] at heq; nomatch P₁.nodeEquiv.injective heq
          | inr νBu2 =>
            have hν2 : νBu2 = uliftN νB := by
              rcases νBu2 with ⟨u2⟩
              exact congrArg ULift.up (Subsingleton.elim (α := Unit) u2 ())
            subst hν2; rfl
      have hliftNC : ∀ {w : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w →
          D₁.CondParityAt νF1 w → D₁.CondParityAt νT1 w →
          ∃ w₂ : PauliOp D₂.Wire,
            D₂.IsPauliSemiweb w₂ ∧
            (∀ i, w₂.symplecticVec (D₂.inputs i) = w.symplecticVec (D₁.inputs i)) ∧
            (∀ ν : D₂.Node, D₂.HasDefect w₂ ν ↔ D₁.HasDefect w (mapBack ν)) ∧
            (∀ νC : C.Node, C.IsSpider νC →
              (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl νC)) ↔
                D₁.HasPiDefect w (P₁.nodeEquiv (.inl νC)))) := by
        intro w hsw hparF hparT
        obtain ⟨wB, o, hswB, hbd, hoB, hsum0, hdefF⟩ := hrestrict_zero hsw hparF hparT
        have hbd' : (B.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wB) =
            (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA w) := by
          rw [boundarySymplectic_pushforwardUlift]; exact hbd
        obtain ⟨w₂, hsw₂, _, hI, _, hDC, hPiC, hDB, _⟩ :=
          P₁.transfer_semiweb_of_sub P₂ hsw (ulift_isPauliSemiweb_pushforward.{u} hswB) hbd'
        refine ⟨w₂, hsw₂, hI, fun ν ↦ ?_, hPiC⟩
        rw [← P₂.nodeEquiv.apply_symm_apply ν]
        cases hz : P₂.nodeEquiv.symm ν with
        | inl νC => rw [hmapBack_inl]; exact hDC νC
        | inr νBu =>
          have hν : νBu = uliftN νB := by
            rcases νBu with ⟨u⟩; exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
          subst hν
          have hdefB : D₂.HasDefect w₂ νB2 ↔ B.HasDefect wB νB :=
            (hDB (uliftN νB)).trans (ulift_hasDefect_pushforward.{u} hswB νB)
          rw [hmapBack_b, hdefB, (nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hclSum
            hswB hneB (fun e _ ↦ hoB e)).1, hsum0, hdefF]
          simp
      obtain ⟨wBF, hswBF, hbdBF, hoBF, hsumBF⟩ := hFflow_rest
      have hbdBF' : (B.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wBF) =
          (A.ulift.{0, u}).boundarySymplectic (P₁.pullbackA (F.flow νF1)) := by
        rw [boundarySymplectic_pushforwardUlift]; exact hbdBF
      obtain ⟨wB2_flow, hswB2_flow, _, hIB2, _, hDCB2, _, hDBB2, hPiBB2⟩ :=
        P₁.transfer_semiweb_of_sub P₂ (F.flow_semiweb νF1 hncF1)
          (ulift_isPauliSemiweb_pushforward.{u} hswBF) hbdBF'
      choose lZ' hlZ' using fun i ↦
        hliftNC (F.lZ_semiweb i) (hFocZ i νF1 hspF1) (hFocZ i νT1 hspT1)
      choose lX' hlX' using fun i ↦
        hliftNC (F.lX_semiweb i) (hFocX i νF1 hspF1) (hFocX i νT1 hspT1)
      have hflow_ex : ∀ ν : D₂.Node, ∃ w₂ : PauliOp D₂.Wire,
          D₂.IsNonCliffordSpider ν →
            D₂.IsPauliSemiweb w₂ ∧
            D₂.noInputSupport w₂ ∧
            D₂.HasPiDefect w₂ ν ∧
            ∀ ν', D₂.HasDefect w₂ ν' →
              D₂.IsNonCliffordSpider ν' ∧ F.le (mapBack ν) (mapBack ν') := by
        intro ν
        by_cases hnc : D₂.IsNonCliffordSpider ν
        · rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νBu =>
            have hν : νBu = uliftN νB := by
              rcases νBu with ⟨u⟩
              exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
            subst hν
            have hEq : ν = νB2 := by rw [← P₂.nodeEquiv.apply_symm_apply ν, hz]
            subst hEq
            refine ⟨wB2_flow, fun _ ↦ ⟨hswB2_flow, ?_, ?_, ?_⟩⟩
            · rw [D₂.noInputSupport_iff]; intro i
              rw [hIB2 i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput νF1 hncF1) i
            · have hpiB : D₂.HasPiDefect wB2_flow νB2 ↔ B.HasPiDefect wBF νB :=
                (hPiBB2 (uliftN νB) hspBu).trans (ulift_hasPiDefect_pushforward.{u} hswBF hspB)
              rw [hpiB, (nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hclSum hswBF
                hneB (fun e _ ↦ hoBF e)).2]
              exact ⟨hsumBF, rfl⟩
            · intro ν' hd'
              rw [← P₂.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
              cases hz' : P₂.nodeEquiv.symm ν' with
              | inr νBu' =>
                have hν' : νBu' = uliftN νB := by
                  rcases νBu' with ⟨u'⟩
                  exact congrArg ULift.up (Subsingleton.elim (α := Unit) u' ())
                subst hν'
                rw [hmapBack_b]; exact ⟨hncB2, F.le_refl νF1 hncF1⟩
              | inl νC' =>
                rw [hz'] at hd'
                rw [hmapBack_b, hmapBack_inl]
                obtain ⟨hnc1', hle⟩ := F.flow_defects νF1 hncF1 _ ((hDCB2 νC').mp hd')
                exact ⟨(hnc_inl_iff νC').mp hnc1', hle⟩
          | inl νC =>
            rw [hz] at hnc
            have hEq : P₂.nodeEquiv (.inl νC) = ν := by
              rw [← hz, P₂.nodeEquiv.apply_symm_apply]
            have hnc1 : D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) :=
              (hnc_inl_iff νC).mpr hnc
            have hspC : C.IsSpider νC := by
              rw [C.isSpider_iff]
              have := ((D₂.isNonCliffordSpider_iff _).mp hnc).1
              rwa [D₂.isSpider_iff, P₂.nodeType_inl] at this
            have hneF : νF1 ≠ P₁.nodeEquiv (.inl νC) := fun h ↦ by
              nomatch P₁.nodeEquiv.injective h
            have hneT : νT1 ≠ P₁.nodeEquiv (.inl νC) := fun h ↦ by
              nomatch P₁.nodeEquiv.injective h
            obtain ⟨w₂, hsw₂, hI, hD, hPiC⟩ := hliftNC (F.flow_semiweb _ hnc1)
              (hFocF _ hnc1 νF1 hspF1 hneF) (hFocF _ hnc1 νT1 hspT1 hneT)
            refine ⟨w₂, fun _ ↦ ⟨hsw₂, ?_, ?_, ?_⟩⟩
            · rw [D₂.noInputSupport_iff]; intro i
              rw [hI i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ hnc1) i
            · rw [← hEq, hPiC νC hspC]; exact F.flow_piDefect _ hnc1
            · intro ν' hd'
              have hd1 := (hD ν').mp hd'
              obtain ⟨hnc1', hle⟩ := F.flow_defects _ hnc1 _ hd1
              rw [← hEq, hmapBack_inl]
              refine ⟨?_, hle⟩
              rw [← P₂.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
              cases hz' : P₂.nodeEquiv.symm ν' with
              | inr νBu' =>
                have hν' : νBu' = uliftN νB := by
                  rcases νBu' with ⟨u'⟩
                  exact congrArg ULift.up (Subsingleton.elim (α := Unit) u' ())
                subst hν'; exact hncB2
              | inl νC' =>
                rw [← P₂.nodeEquiv.apply_symm_apply ν', hz', hmapBack_inl] at hnc1'
                exact (hnc_inl_iff νC').mp hnc1'
        · exact ⟨1, fun h ↦ (hnc h).elim⟩
      choose flow' hflow' using hflow_ex
      rw [D₂.hasZXFlow_iff]
      refine ⟨{
        le := fun a b ↦ F.le (mapBack a) (mapBack b)
        le_refl := fun ν hnc ↦ F.le_refl _ (hmapBack_nc ν hnc)
        le_trans := fun a b c ha hb hc ↦
          F.le_trans _ _ _ (hmapBack_nc a ha) (hmapBack_nc b hb) (hmapBack_nc c hc)
        le_antisymm := fun a b ha hb h1 h2 ↦
          hmapBack_inj a b (F.le_antisymm _ _ (hmapBack_nc a ha) (hmapBack_nc b hb) h1 h2)
        lZ := lZ'
        lX := lX'
        flow := flow'
        lZ_semiweb := fun i ↦ (hlZ' i).1
        lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
          rw [(hlZ' i).2.1 i']; exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
        lZ_defects := fun i ν hd ↦ by
          have hd1 := ((hlZ' i).2.2.1 ν).mp hd
          have hnc1 := F.lZ_defects i _ hd1
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc1 ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νBu =>
            have hν : νBu = uliftN νB := by
              rcases νBu with ⟨u⟩
              exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
            subst hν; exact hncB2
          | inl νC =>
            rw [hz, hmapBack_inl] at hnc1; exact (hnc_inl_iff νC).mp hnc1
        lX_semiweb := fun i ↦ (hlX' i).1
        lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
          rw [(hlX' i).2.1 i']; exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
        lX_defects := fun i ν hd ↦ by
          have hd1 := ((hlX' i).2.2.1 ν).mp hd
          have hnc1 := F.lX_defects i _ hd1
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc1 ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νBu =>
            have hν : νBu = uliftN νB := by
              rcases νBu with ⟨u⟩
              exact congrArg ULift.up (Subsingleton.elim (α := Unit) u ())
            subst hν; exact hncB2
          | inl νC =>
            rw [hz, hmapBack_inl] at hnc1; exact (hnc_inl_iff νC).mp hnc1
        flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
        flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
        flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
        flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
      }⟩
  · exact (spiderPair_not_hasZXFlow_of_empty_bd hk col α β P₁ hneB (.inl hncα) hflow).elim

/-- **Theorem 4.9 (`thm:full-sp-fusion-pres`, right-to-left)**: full spider unfusion preserves
`HasZXFlow` from right to left as long as a Clifford spider is not unfused into two non-Clifford
spiders. -/
theorem fullSpiderFusion_preserves_hasZXFlow_rl {D₁ D₂ : ZXDiagram.{u} n m}
    {p₁ q₁ p₂ q₂ k : ℕ} (hk : 0 < k) (col : SpiderColor) (α β : ℝ)
    {C : ZXDiagram.{u} (n + (q₁ + q₂)) (m + (p₁ + p₂))}
    (P₁ : PlugData D₁ C (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).ulift)
    (P₂ : PlugData D₂ C (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).ulift)
    (hguard : ¬ (IsCliffordPhase (α + β) ∧ ¬ IsCliffordPhase α ∧ ¬ IsCliffordPhase β))
    (hflow : D₂.HasZXFlow) : D₁.HasZXFlow := by
  classical
  by_cases hcl : IsCliffordPhase α ∨ IsCliffordPhase β
  · exact (sp_ext_preserves_hasZXFlow hk col α β hcl P₁ P₂).mpr hflow
  push Not at hcl
  obtain ⟨hncα, hncβ⟩ := hcl
  have hncSum : ¬ IsCliffordPhase (α + β) := fun h ↦ hguard ⟨h, hncα, hncβ⟩
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  by_cases hneB : (B.adjWires νB).Nonempty
  · obtain ⟨F, hFoc⟩ :=
      (D₂.hasFocusedZXFlow_iff).mp ((D₂.hasZXFlow_iff_hasFocusedZXFlow).mp hflow)
    obtain ⟨hFocZ, hFocX, hFocF⟩ := (F.isFocused_iff).mp hFoc
    have hspF : A.IsSpider νF :=
      (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspT : A.IsSpider νT :=
      (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspB : B.IsSpider νB :=
      (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspFu : (A.ulift.{0, u}).IsSpider (uliftN νF) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νF).mp hspF)
    have hspTu : (A.ulift.{0, u}).IsSpider (uliftN νT) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νT).mp hspT)
    have hspBu : (B.ulift.{0, u}).IsSpider (uliftN νB) :=
      ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff νB).mp hspB)
    have hneF : (A.adjWires νF).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    have hneT : (A.adjWires νT).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    let νF1 : D₁.Node := P₁.nodeEquiv (.inr (uliftN νF))
    let νT1 : D₁.Node := P₁.nodeEquiv (.inr (uliftN νT))
    let νB2 : D₂.Node := P₂.nodeEquiv (.inr (uliftN νB))
    have hspB2 : D₂.IsSpider νB2 := by
      rw [D₂.isSpider_iff, P₂.nodeType_inr]; exact ((B.ulift.{0, u}).isSpider_iff _).mp hspBu
    have hncF1 : D₁.IsNonCliffordSpider νF1 := by
      rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr]
      exact ⟨(A.isSpider_iff νF).mp hspF, hncα⟩
    have hncT1 : D₁.IsNonCliffordSpider νT1 := by
      rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr]
      exact ⟨(A.isSpider_iff νT).mp hspT, hncβ⟩
    have hncB2 : D₂.IsNonCliffordSpider νB2 := by
      rw [D₂.isNonCliffordSpider_iff, P₂.phase_inr]; exact ⟨hspB2, hncSum⟩
    have hnc_inl_iff : ∀ νC : C.Node,
        D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) ↔
          D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) := fun νC ↦ by
      simp only [isNonCliffordSpider_iff, isSpider_iff, P₁.nodeType_inl, P₂.nodeType_inl,
        P₁.phase_inl, P₂.phase_inl]
    let collapse : D₁.Node → D₂.Node := fun ν ↦
      match P₁.nodeEquiv.symm ν with
      | .inl νC => P₂.nodeEquiv (.inl νC)
      | .inr _ => νB2
    have hcol_inl : ∀ νC : C.Node,
        collapse (P₁.nodeEquiv (.inl νC)) = P₂.nodeEquiv (.inl νC) :=
      fun νC ↦ by simp [collapse]
    have hcol_F : collapse νF1 = νB2 := by simp [collapse, νF1]
    have hcol_T : collapse νT1 = νB2 := by simp [collapse, νT1]
    have hcol_nc : ∀ ν : D₁.Node, D₁.IsNonCliffordSpider ν →
      D₂.IsNonCliffordSpider (collapse ν) := by
      intro ν hnc
      rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc ⊢
      cases hz : P₁.nodeEquiv.symm ν with
      | inl νC => rw [hz] at hnc; rw [hcol_inl]; exact (hnc_inl_iff νC).mp hnc
      | inr νAu =>
        have hν : νAu = uliftN νF ∨ νAu = uliftN νT := by
          rcases νAu with ⟨νA⟩; cases νA <;> [exact .inl rfl; exact .inr rfl]
        rcases hν with rfl | rfl
        · rw [hcol_F]; exact hncB2
        · rw [hcol_T]; exact hncB2
    let le' : D₁.Node → D₁.Node → Prop := fun a b ↦
      a = b ∨ (collapse a ≠ collapse b ∧ F.le (collapse a) (collapse b))
    -- Lift any semiweb `w` on `D₂` with `CondParityAt νB2 w` (zero parity at `νB2`).
    have hliftPar : ∀ {w : PauliOp D₂.Wire},
        D₂.IsPauliSemiweb w → D₂.CondParityAt νB2 w →
        ∃ w₁ : PauliOp D₁.Wire,
          D₁.IsPauliSemiweb w₁ ∧
          (∀ i, w₁.symplecticVec (D₁.inputs i) = w.symplecticVec (D₂.inputs i)) ∧
          (∀ ν : D₁.Node, D₁.HasDefect w₁ ν ↔ D₂.HasDefect w (collapse ν)) ∧
          (∀ νC : C.Node, C.IsSpider νC →
            (D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl νC)) ↔
              D₂.HasPiDefect w (P₂.nodeEquiv (.inl νC)))) := by
      intro w hsw hparB
      have hswBu := ((P₂.isPauliSemiweb_iff w).mp hsw).2
      have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
      obtain ⟨wA, o, hswA, hbd, hoB, hoA, hsumT, hsumF⟩ :=
        spiderPair_extend col p₁ q₁ p₂ q₂ k hk α β hswB 0
      have hphB : B.phase νB = α + β := rfl
      have hsumB0 : (∑ e ∈ B.adjWires νB,
          col.sameBit (pullbackUlift.{u} (P₂.pullbackA w)) e) = 0 := by
        have h1 : B.CondParityAt νB (pullbackUlift.{u} (P₂.pullbackA w)) :=
          (ulift_condParityAt_pullback.{u} (P₂.pullbackA w) νB).mpr
            ((P₂.condParityAt_inr_iff (uliftN νB) w).mp hparB)
        have h2 := (B.condParityAt_iff_parityBit_eq_zero hswB hspB).mp h1
        rw [parityBit_spider_eq_of_const_opp col (ν := νB) rfl hswB hneB (fun e _ ↦ hoB e),
          hphB,
          oddHalfPiBit_of_not_isOddHalfPiMultiple (not_isOddHalfPiMultiple_of_not_clifford hncSum),
          mul_zero, add_zero] at h2
        exact h2
      have hbd' : (A.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wA) =
          (B.ulift.{0, u}).boundarySymplectic (P₂.pullbackA w) := by
        rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      obtain ⟨w₁, hsw₁, _, hI, _, hDC, hPiC, hDA, _⟩ :=
        P₂.transfer_semiweb_of_sub P₁ hsw (ulift_isPauliSemiweb_pushforward.{u} hswA) hbd'
      refine ⟨w₁, hsw₁, hI, fun ν ↦ ?_, hPiC⟩
      rw [← P₁.nodeEquiv.apply_symm_apply ν]
      cases hz : P₁.nodeEquiv.symm ν with
      | inl νC => rw [hcol_inl]; exact hDC νC
      | inr νAu =>
        have hν : νAu = uliftN νF ∨ νAu = uliftN νT := by
          rcases νAu with ⟨νA⟩; cases νA <;> [exact .inl rfl; exact .inr rfl]
        have hdB : D₂.HasDefect w νB2 ↔ o = 1 := by
          have h1 : D₂.HasDefect w νB2 ↔
              B.HasDefect (pullbackUlift.{u} (P₂.pullbackA w)) νB :=
            (P₂.hasDefect_inr_iff hsw (uliftN νB)).trans
              (ulift_hasDefect_pullback.{u} hswBu νB).symm
          rw [h1, (nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB hneB
            (fun e _ ↦ hoB e)).1, hsumB0]
          simp
        rcases hν with rfl | rfl
        · have h1 : D₁.HasDefect w₁ νF1 ↔ A.HasDefect wA νF :=
            (hDA (uliftN νF)).trans (ulift_hasDefect_pushforward.{u} hswA νF)
          rw [hcol_F, h1, (nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hncα hswA
            hneF (fun e _ ↦ hoA e)).1, hsumF, hsumB0, add_zero, hdB]
          simp
        · have h1 : D₁.HasDefect w₁ νT1 ↔ A.HasDefect wA νT :=
            (hDA (uliftN νT)).trans (ulift_hasDefect_pushforward.{u} hswA νT)
          rw [hcol_T, h1, (nonClifford_spider_defects_of_const_opp col (ν := νT) rfl hncβ hswA
            hneT (fun e _ ↦ hoA e)).1, hsumT, hdB]
          simp
    -- Lift `F.flow νB2` with tunable `flip ∈ {0, 1}` to serve `νF1` and `νT1`.
    have hliftBflow : ∀ b : Bool,
        ∃ w₁ : PauliOp D₁.Wire,
          D₁.IsPauliSemiweb w₁ ∧
          D₁.noInputSupport w₁ ∧
          D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inr (uliftN (b : A.Node)))) ∧
          ¬ D₁.HasDefect w₁ (P₁.nodeEquiv (.inr (uliftN (!b : A.Node)))) ∧
          (∀ νC : C.Node, D₁.HasDefect w₁ (P₁.nodeEquiv (.inl νC)) ↔
            D₂.HasDefect (F.flow νB2) (P₂.nodeEquiv (.inl νC))) := by
      intro b
      have hsw := F.flow_semiweb νB2 hncB2
      have hswBu := ((P₂.isPauliSemiweb_iff _).mp hsw).2
      have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
      obtain ⟨wA, o, hswA, hbd, hoB, hoA, hsumT, hsumF⟩ :=
        spiderPair_extend col p₁ q₁ p₂ q₂ k hk α β hswB (if b then 1 else 0)
      change (∑ e ∈ A.adjWires νT, col.sameBit wA e) = (if b then 1 else 0) at hsumT
      change (∑ e ∈ A.adjWires νF, col.sameBit wA e) =
        (∑ e ∈ B.adjWires νB, col.sameBit (pullbackUlift.{u} (P₂.pullbackA (F.flow νB2))) e) +
          (if b then 1 else 0) at hsumF
      have hpiB : B.HasPiDefect (pullbackUlift.{u} (P₂.pullbackA (F.flow νB2))) νB :=
        (ulift_hasPiDefect_pullback.{u} hswBu hspB).mpr
          ((P₂.hasPiDefect_inr_iff hsw hspBu).mp (F.flow_piDefect νB2 hncB2))
      obtain ⟨hsB1, ho0⟩ :=
        (nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB
          hneB (fun e _ ↦ hoB e)).2.mp hpiB
      have hbd' : (A.ulift.{0, u}).boundarySymplectic (pushforwardUlift.{u} wA) =
          (B.ulift.{0, u}).boundarySymplectic (P₂.pullbackA (F.flow νB2)) := by
        rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      obtain ⟨w₁, hsw₁, _, hI, _, hDC, _, hDA, hPiA⟩ :=
        P₂.transfer_semiweb_of_sub P₁ hsw (ulift_isPauliSemiweb_pushforward.{u} hswA) hbd'
      refine ⟨w₁, hsw₁, ?_, ?_, ?_, hDC⟩
      · rw [D₁.noInputSupport_iff]; intro i
        rw [hI i]; exact (D₂.noInputSupport_iff _).mp (F.flow_noInput νB2 hncB2) i
      · cases b with
        | false =>
          have h1 : D₁.HasPiDefect w₁ νF1 ↔ A.HasPiDefect wA νF :=
            (hPiA (uliftN νF) hspFu).trans (ulift_hasPiDefect_pushforward.{u} hswA hspF)
          exact h1.mpr ((nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hncα hswA
            hneF (fun e _ ↦ hoA e)).2.mpr ⟨by rw [hsumF, hsB1]; simp, ho0⟩)
        | true =>
          have h1 : D₁.HasPiDefect w₁ νT1 ↔ A.HasPiDefect wA νT :=
            (hPiA (uliftN νT) hspTu).trans (ulift_hasPiDefect_pushforward.{u} hswA hspT)
          exact h1.mpr ((nonClifford_spider_defects_of_const_opp col (ν := νT) rfl hncβ hswA
            hneT (fun e _ ↦ hoA e)).2.mpr ⟨by rw [hsumT]; simp, ho0⟩)
      · cases b with
        | false =>
          have h1 : D₁.HasDefect w₁ νT1 ↔ A.HasDefect wA νT :=
            (hDA (uliftN νT)).trans (ulift_hasDefect_pushforward.{u} hswA νT)
          intro hd
          have h2 := (nonClifford_spider_defects_of_const_opp col (ν := νT) rfl hncβ hswA
            hneT (fun e _ ↦ hoA e)).1.mp (h1.mp hd)
          rw [hsumT, ho0] at h2; simp at h2
        | true =>
          have h1 : D₁.HasDefect w₁ νF1 ↔ A.HasDefect wA νF :=
            (hDA (uliftN νF)).trans (ulift_hasDefect_pushforward.{u} hswA νF)
          intro hd
          have h2 := (nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hncα hswA
            hneF (fun e _ ↦ hoA e)).1.mp (h1.mp hd)
          rw [hsumF, hsB1, ho0] at h2
          simp only [↓reduceIte, zmod2_add_self, ne_eq, not_true_eq_false, false_or] at h2
          exact absurd h2 (by decide)
    choose lZ' hlZ' using fun i ↦ hliftPar (F.lZ_semiweb i) (hFocZ i νB2 hspB2)
    choose lX' hlX' using fun i ↦ hliftPar (F.lX_semiweb i) (hFocX i νB2 hspB2)
    obtain ⟨wF', hswF', hnoIF', hpiF', hnoTF', hDCF'⟩ := hliftBflow false
    obtain ⟨wT', hswT', hnoIT', hpiT', hnoFT', hDCT'⟩ := hliftBflow true
    have hflow_ex : ∀ ν : D₁.Node, ∃ w₁ : PauliOp D₁.Wire,
        D₁.IsNonCliffordSpider ν →
          D₁.IsPauliSemiweb w₁ ∧
          D₁.noInputSupport w₁ ∧
          D₁.HasPiDefect w₁ ν ∧
          ∀ ν', D₁.HasDefect w₁ ν' → D₁.IsNonCliffordSpider ν' ∧ le' ν ν' := by
      intro ν
      by_cases hnc : D₁.IsNonCliffordSpider ν
      · rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc
        cases hz : P₁.nodeEquiv.symm ν with
        | inr νAu =>
          have hν : νAu = uliftN νF ∨ νAu = uliftN νT := by
            rcases νAu with ⟨νA⟩; cases νA <;> [exact .inl rfl; exact .inr rfl]
          rcases hν with rfl | rfl
          · have hEq : ν = νF1 := by rw [← P₁.nodeEquiv.apply_symm_apply ν, hz]
            subst hEq
            refine ⟨wF', fun _ ↦ ⟨hswF', hnoIF', hpiF', fun ν' hd' ↦ ?_⟩⟩
            rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
            cases hz' : P₁.nodeEquiv.symm ν' with
            | inr νAu' =>
              have hν' : νAu' = uliftN νF ∨ νAu' = uliftN νT := by
                rcases νAu' with ⟨νA'⟩; cases νA' <;> [exact .inl rfl; exact .inr rfl]
              rcases hν' with rfl | rfl
              · exact ⟨hncF1, .inl rfl⟩
              · rw [hz'] at hd'; exact (hnoTF' hd').elim
            | inl νC' =>
              rw [hz'] at hd'
              obtain ⟨hnc2', hle⟩ := F.flow_defects νB2 hncB2 _ ((hDCF' νC').mp hd')
              refine ⟨(hnc_inl_iff νC').mpr hnc2', .inr ⟨?_, ?_⟩⟩
              · rw [hcol_F, hcol_inl]; intro h; nomatch P₂.nodeEquiv.injective h
              · rwa [hcol_F, hcol_inl]
          · have hEq : ν = νT1 := by rw [← P₁.nodeEquiv.apply_symm_apply ν, hz]
            subst hEq
            refine ⟨wT', fun _ ↦ ⟨hswT', hnoIT', hpiT', fun ν' hd' ↦ ?_⟩⟩
            rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
            cases hz' : P₁.nodeEquiv.symm ν' with
            | inr νAu' =>
              have hν' : νAu' = uliftN νF ∨ νAu' = uliftN νT := by
                rcases νAu' with ⟨νA'⟩; cases νA' <;> [exact .inl rfl; exact .inr rfl]
              rcases hν' with rfl | rfl
              · rw [hz'] at hd'; exact (hnoFT' hd').elim
              · exact ⟨hncT1, .inl rfl⟩
            | inl νC' =>
              rw [hz'] at hd'
              obtain ⟨hnc2', hle⟩ := F.flow_defects νB2 hncB2 _ ((hDCT' νC').mp hd')
              refine ⟨(hnc_inl_iff νC').mpr hnc2', .inr ⟨?_, ?_⟩⟩
              · rw [hcol_T, hcol_inl]; intro h; nomatch P₂.nodeEquiv.injective h
              · rwa [hcol_T, hcol_inl]
        | inl νC =>
          rw [hz] at hnc
          have hEq : P₁.nodeEquiv (.inl νC) = ν := by
            rw [← hz, P₁.nodeEquiv.apply_symm_apply]
          have hnc2 : D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) :=
            (hnc_inl_iff νC).mp hnc
          have hspC : C.IsSpider νC := by
            rw [C.isSpider_iff]
            have := ((D₁.isNonCliffordSpider_iff _).mp hnc).1
            rwa [D₁.isSpider_iff, P₁.nodeType_inl] at this
          have hneB2 : νB2 ≠ P₂.nodeEquiv (.inl νC) := fun h ↦ by
            nomatch P₂.nodeEquiv.injective h
          obtain ⟨w₁, hsw₁, hI, hD, hPiC⟩ := hliftPar (F.flow_semiweb _ hnc2)
            (hFocF _ hnc2 νB2 hspB2 hneB2)
          refine ⟨w₁, fun _ ↦ ⟨hsw₁, ?_, ?_, ?_⟩⟩
          · rw [D₁.noInputSupport_iff]; intro i
            rw [hI i]; exact (D₂.noInputSupport_iff _).mp (F.flow_noInput _ hnc2) i
          · rw [← hEq, hPiC νC hspC]; exact F.flow_piDefect _ hnc2
          · intro ν' hd'
            obtain ⟨hnc2', hle⟩ := F.flow_defects _ hnc2 _ ((hD ν').mp hd')
            rw [← hEq]
            refine ⟨?_, ?_⟩
            · rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hnc2' ⊢
              cases hz' : P₁.nodeEquiv.symm ν' with
              | inr νAu' =>
                have hν' : νAu' = uliftN νF ∨ νAu' = uliftN νT := by
                  rcases νAu' with ⟨νA'⟩; cases νA' <;> [exact .inl rfl; exact .inr rfl]
                rcases hν' with rfl | rfl <;> [exact hncF1; exact hncT1]
              | inl νC' =>
                rw [hz', hcol_inl] at hnc2'; exact (hnc_inl_iff νC').mpr hnc2'
            · by_cases hEq' : P₁.nodeEquiv (.inl νC) = ν'
              · exact .inl hEq'
              · refine .inr ⟨fun hcolEq ↦ hEq' ?_, by rwa [hcol_inl]⟩
                rw [hcol_inl] at hcolEq
                rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hcolEq ⊢
                cases hz' : P₁.nodeEquiv.symm ν' with
                | inr νAu' =>
                  have hν' : νAu' = uliftN νF ∨ νAu' = uliftN νT := by
                    rcases νAu' with ⟨νA'⟩; cases νA' <;> [exact .inl rfl; exact .inr rfl]
                  rcases hν' with rfl | rfl
                  · rw [hz', hcol_F] at hcolEq; nomatch P₂.nodeEquiv.injective hcolEq
                  · rw [hz', hcol_T] at hcolEq; nomatch P₂.nodeEquiv.injective hcolEq
                | inl νC' =>
                  rw [hz', hcol_inl] at hcolEq
                  have hCeq := Sum.inl.inj (P₂.nodeEquiv.injective hcolEq); subst hCeq; rfl
      · exact ⟨1, fun h ↦ (hnc h).elim⟩
    choose flow' hflow' using hflow_ex
    rw [D₁.hasZXFlow_iff]
    refine ⟨{
      le := le'
      le_refl := fun _ _ ↦ .inl rfl
      le_trans := fun a b c ha hb hc h1 h2 ↦ by
        rcases h1 with rfl | ⟨hne1, hle1⟩
        · exact h2
        · rcases h2 with rfl | ⟨hne2, hle2⟩
          · exact .inr ⟨hne1, hle1⟩
          · refine .inr ⟨fun heq ↦ hne1 ?_,
              F.le_trans _ _ _ (hcol_nc a ha) (hcol_nc b hb) (hcol_nc c hc) hle1 hle2⟩
            rw [← heq] at hle2
            exact F.le_antisymm _ _ (hcol_nc a ha) (hcol_nc b hb) hle1 hle2
      le_antisymm := fun a b ha hb h1 h2 ↦ by
        rcases h1 with rfl | ⟨hne1, hle1⟩
        · rfl
        · rcases h2 with rfl | ⟨_, hle2⟩
          · rfl
          · exact (hne1 (F.le_antisymm _ _ (hcol_nc a ha) (hcol_nc b hb) hle1 hle2)).elim
      lZ := lZ'
      lX := lX'
      flow := flow'
      lZ_semiweb := fun i ↦ (hlZ' i).1
      lZ_input := fun i ↦ (D₁.isInputZ_iff i _).mpr fun i' ↦ by
        rw [(hlZ' i).2.1 i']; exact (D₂.isInputZ_iff i _).mp (F.lZ_input i) i'
      lZ_defects := fun i ν hd ↦ by
        have hnc2 := F.lZ_defects i _ (((hlZ' i).2.2.1 ν).mp hd)
        rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc2 ⊢
        cases hz : P₁.nodeEquiv.symm ν with
        | inr νAu =>
          have hν : νAu = uliftN νF ∨ νAu = uliftN νT := by
            rcases νAu with ⟨νA⟩; cases νA <;> [exact .inl rfl; exact .inr rfl]
          rcases hν with rfl | rfl <;> [exact hncF1; exact hncT1]
        | inl νC => rw [hz, hcol_inl] at hnc2; exact (hnc_inl_iff νC).mpr hnc2
      lX_semiweb := fun i ↦ (hlX' i).1
      lX_input := fun i ↦ (D₁.isInputX_iff i _).mpr fun i' ↦ by
        rw [(hlX' i).2.1 i']; exact (D₂.isInputX_iff i _).mp (F.lX_input i) i'
      lX_defects := fun i ν hd ↦ by
        have hnc2 := F.lX_defects i _ (((hlX' i).2.2.1 ν).mp hd)
        rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc2 ⊢
        cases hz : P₁.nodeEquiv.symm ν with
        | inr νAu =>
          have hν : νAu = uliftN νF ∨ νAu = uliftN νT := by
            rcases νAu with ⟨νA⟩; cases νA <;> [exact .inl rfl; exact .inr rfl]
          rcases hν with rfl | rfl <;> [exact hncF1; exact hncT1]
        | inl νC => rw [hz, hcol_inl] at hnc2; exact (hnc_inl_iff νC).mpr hnc2
      flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
      flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
      flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
      flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
    }⟩
  · exact (spiderDiagram_not_hasZXFlow_of_empty_bd col (α + β) P₂ hneB hncSum hflow).elim

end ZXDiagram

end Papers.arxiv_2603_09580
