module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02245.IsoTNSDefs
public import Papers.arxiv_2602_02245.IsoTNSSampling
public import Papers.arxiv_2602_02245.IsoTNSRowTopK

import Mathlib.Data.Finset.Card

/-!
# Algorithm 6: Full 2D isoTNS Greedy Top-K Search

This module formalizes Algorithm 6 (`alg:iso_topK`, `main.tex`,
lines 569–580 and 616–635), building on the row top-$K$ sweep of `IsoTNSRowTopK`:

- `PEPSGrid.contractTopKToRowState`: exact top-$K$ MPO-MPS contraction (`eq:R2_K`) moving the
  `k`-index and orthogonality center back to column `0` of the next row.
- `PEPSGrid.stackTopKRun` and `PEPSGrid.isoTopKRun`: Algorithm 6 (`alg:iso_topK`).
- `PEPSGrid.isoTopKRun_injective`, `PEPSGrid.isoTopKRun_probs_eq`, and
  `PEPSGrid.isoTopKRun_recovers_support`: pairwise distinctness, exact Born probabilities, and
  complete support recovery (with probability sum `‖g.state‖²`) whenever the number of
  positive-probability 2D configurations is at most `K`.
-/

open scoped BigOperators Matrix ComplexConjugate

public section

namespace Papers.arxiv_2602_02245

open DimVec

private theorem sum_swap_3_topK2 {ι₁ ι₂ ι₃ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [AddCommMonoid α] (f : ι₁ → ι₂ → ι₃ → α) :
    ∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c = ∑ c : ι₃, ∑ a : ι₁, ∑ b : ι₂, f a b c := by
  calc
    ∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c
        = ∑ a : ι₁, ∑ c : ι₃, ∑ b : ι₂, f a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι₃, ∑ a : ι₁, ∑ b : ι₂, f a b c := Finset.sum_comm

namespace PEPSGrid

/-- Output of Algorithm 6 (`alg:iso_topK`, lines 616–635) on an `(M + 1) × (N + 1)` 2D isoTNS. -/
structure TopKResult (M N d : ℕ) where
  /-- Number of retained 2D configurations (`≤ K`). -/
  kOut : ℕ
  /-- The retained 2D spin configurations `Fin (M + 1) → Fin (N + 1) → Fin d`. -/
  strings : Fin kOut → Fin (M + 1) → Fin (N + 1) → Fin d
  /-- Born probabilities of the retained configurations. -/
  probs : Fin kOut → ℝ

/-- Contract a `DownMPSTopK` with the next row MPO `w` and right-canonicalize via
`DownMPSTopK.contractAndCanonicalizeChain` (`eq:R2_K`), returning the `RowTopKState` at column `0`
of the next row. -/
noncomputable def contractTopKToRowState {α : Type*} {d kOut : ℕ} :
    ∀ {N b0 : ℕ} {vMid : DimVec (N + 1)} {bRest : DimVec N},
      (Fin kOut → α) → DownMPSTopK kOut vMid 1 →
      RowMPO d vMid (.cons b0 bRest) 1 → RowTopKState α d N b0 1 bRest
  | 0, _, .cons m0 .nil, .nil, prefixes, .last S, .cons W .nil =>
    { kCount := kOut
      bR := 1
      prefixes := prefixes
      head := fun k σ b ↦ Matrix.of fun _ _ ↦ ∑ u : Fin m0, S k u 0 0 * W σ u b 0 0
      tail := .nil }
  | _ + 1, _, .cons m0 _, .cons _ _, prefixes,
      .cons (bR := bR1) S tailS, .cons (bR := bR2) W tailW =>
    let fac := DownMPSTopK.contractAndCanonicalizeChain tailS tailW
    let site : Fin d → Fin _ → Matrix (Fin 1) (Fin (bR1 * bR2)) ℂ :=
      fun σ b ↦ Matrix.of fun _ r ↦
        let rp := finProdFinEquiv.symm r
        ∑ u : Fin m0, S u 0 rp.1 * W σ u b 0 rp.2
    { kCount := kOut
      bR := fac.rank
      prefixes := prefixes
      head := fun k σ b ↦ site σ b * fac.Lmat k
      tail := fac.row }

/-- `contractTopKToRowState` always yields a right-canonical `RowTopKState`. -/
theorem contractTopKToRowState_isRightCanonical {α : Type*} {d kOut : ℕ} :
    ∀ {N b0 : ℕ} {vMid : DimVec (N + 1)} {bRest : DimVec N}
      (prefixes : Fin kOut → α) (dm : DownMPSTopK kOut vMid 1)
      (w : RowMPO d vMid (.cons b0 bRest) 1),
      (contractTopKToRowState prefixes dm w).IsRightCanonical
  | 0, _, .cons _ .nil, .nil, _, .last _, .cons _ .nil =>
    (RowTopKState.isRightCanonical_iff _).mpr RowMPS.isAllRightDownIsometric_nil
  | _ + 1, _, .cons _ _, .cons _ _, _, .cons _ tailS, .cons _ tailW =>
    (RowTopKState.isRightCanonical_iff _).mpr
      (DownMPSTopK.contractAndCanonicalizeChain tailS tailW).isRightIso

/-- `contractTopKToRowState` preserves `kCount` definitionally. -/
theorem contractTopKToRowState_kCount {α : Type*} {d kOut : ℕ} :
    ∀ {N b0 : ℕ} {vMid : DimVec (N + 1)} {bRest : DimVec N}
      (prefixes : Fin kOut → α) (dm : DownMPSTopK kOut vMid 1)
      (w : RowMPO d vMid (.cons b0 bRest) 1),
      (contractTopKToRowState prefixes dm w).kCount = kOut
  | 0, _, .cons _ .nil, .nil, _, .last _, .cons _ .nil => rfl
  | _ + 1, _, .cons _ _, .cons _ _, _, .cons _ _, .cons _ _ => rfl

/-- Exact prefix preservation for `contractTopKToRowState`. -/
theorem contractTopKToRowState_prefixes {α : Type*} {d kOut : ℕ} :
    ∀ {N b0 : ℕ} {vMid : DimVec (N + 1)} {bRest : DimVec N}
      (prefixes : Fin kOut → α) (dm : DownMPSTopK kOut vMid 1)
      (w : RowMPO d vMid (.cons b0 bRest) 1)
      (m : Fin (contractTopKToRowState prefixes dm w).kCount),
      (contractTopKToRowState prefixes dm w).prefixes m =
        prefixes (Fin.cast (contractTopKToRowState_kCount prefixes dm w) m)
  | 0, _, .cons _ .nil, .nil, _, .last _, .cons _ .nil, _ => rfl
  | _ + 1, _, .cons _ _, .cons _ _, _, .cons _ _, .cons _ _, _ => rfl

/-- Exact vertical contraction property of `contractTopKToRowState` (`eq:R2_K`). -/
theorem contractTopKToRowState_eval {α : Type*} {d kOut : ℕ} :
    ∀ {N b0 : ℕ} {vMid : DimVec (N + 1)} {bRest : DimVec N}
      (prefixes : Fin kOut → α) (dm : DownMPSTopK kOut vMid 1)
      (w : RowMPO d vMid (.cons b0 bRest) 1)
      (m : Fin (contractTopKToRowState prefixes dm w).kCount)
      (σ : Fin (N + 1) → Fin d) (b : BondIdx (.cons b0 bRest)),
      ((contractTopKToRowState prefixes dm w).branchRow m).eval σ b =
        ∑ u : BondIdx vMid,
          dm.eval (Fin.cast (contractTopKToRowState_kCount prefixes dm w) m) u * w.eval σ u b
  | 0, b0, .cons m0 .nil, .nil, prefixes, .last S, .cons W .nil, m, σ, .cons b₀ .nil => by
    rw [RowTopKState.branchRow_eq]
    change (RowMPS.cons (fun σ b ↦ Matrix.of fun _ _ ↦ ∑ u : Fin m0, S m u 0 0 * W σ u b 0 0)
        RowMPS.nil).eval σ (.cons b₀ .nil) = _
    rw [RowMPS.eval_eq, RowMPS.evalVec_cons, sum_bondIdx_cons]
    simp only [sum_bondIdx_nil, DownMPSTopK.eval_eq, DownMPSTopK.evalVec_last, RowMPO.eval_eq,
      RowMPO.evalVec_cons, RowMPO.evalVec_nil, RowMPS.evalVec_nil, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, mul_one, Matrix.of_apply]
    rfl
  | _ + 1, b0, .cons m0 _, .cons _ _, prefixes,
      .cons (bR := bR1) S tailS, .cons (bR := bR2) W tailW, m, σ, .cons b₀ bR' => by
    set fac := DownMPSTopK.contractAndCanonicalizeChain tailS tailW
    let site : Fin d → Fin b0 → Matrix (Fin 1) (Fin (bR1 * bR2)) ℂ :=
      fun σ b ↦ Matrix.of fun _ r ↦
        let rp := finProdFinEquiv.symm r
        ∑ u : Fin m0, S u 0 rp.1 * W σ u b 0 rp.2
    let m' : Fin kOut := m
    rw [RowTopKState.branchRow_eq]
    change (RowMPS.cons (fun σ b ↦ site σ b * fac.Lmat m') fac.row).eval σ (.cons b₀ bR') =
      ∑ u : BondIdx (.cons m0 _),
        (DownMPSTopK.cons S tailS).eval m' u * (RowMPO.cons W tailW).eval σ u (.cons b₀ bR')
    rw [RowMPS.eval_eq, RowMPS.evalVec_cons, ← Matrix.mulVec_mulVec]
    change ∑ r : Fin (bR1 * bR2),
        (∑ u₀ : Fin m0, S u₀ 0 (finProdFinEquiv.symm r).1 *
          W (σ 0) u₀ b₀ 0 (finProdFinEquiv.symm r).2) *
          (fac.Lmat m' *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') r = _
    have hsplit := Fintype.sum_equiv finProdFinEquiv.symm
      (fun r : Fin (bR1 * bR2) ↦ (∑ u₀ : Fin m0, S u₀ 0 (finProdFinEquiv.symm r).1 *
        W (σ 0) u₀ b₀ 0 (finProdFinEquiv.symm r).2) *
        (fac.Lmat m' *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') r)
      (fun p : Fin bR1 × Fin bR2 ↦ (∑ u₀ : Fin m0, S u₀ 0 p.1 * W (σ 0) u₀ b₀ 0 p.2) *
        (fac.Lmat m' *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') (finProdFinEquiv p))
      (fun r ↦ by simp only [Equiv.apply_symm_apply])
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [fac.eval_eq m' (σ ∘ Fin.succ) bR']
    rw [sum_bondIdx_cons]
    calc
      ∑ r1 : Fin bR1, ∑ r2 : Fin bR2,
          (∑ u₀ : Fin m0, S u₀ 0 r1 * W (σ 0) u₀ b₀ 0 r2) *
            ∑ uR, tailS.evalVec m' uR r1 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2
          = ∑ r1 : Fin bR1, ∑ r2 : Fin bR2, ∑ u₀ : Fin m0, ∑ uR,
              (S u₀ 0 r1 * tailS.evalVec m' uR r1) *
                (W (σ 0) u₀ b₀ 0 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2) := by
            refine Finset.sum_congr rfl fun r1 _ ↦ Finset.sum_congr rfl fun r2 _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun uR _ ↦ by ring
      _ = ∑ u₀ : Fin m0, ∑ uR,
            (∑ r1 : Fin bR1, S u₀ 0 r1 * tailS.evalVec m' uR r1) *
              (∑ r2 : Fin bR2, W (σ 0) u₀ b₀ 0 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2) := by
            rw [sum_swap_3_topK2 fun r1 r2 u₀ ↦ ∑ uR,
              (S u₀ 0 r1 * tailS.evalVec m' uR r1) *
                (W (σ 0) u₀ b₀ 0 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2)]
            refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
            rw [sum_swap_3_topK2 fun r1 r2 uR ↦
              (S u₀ 0 r1 * tailS.evalVec m' uR r1) *
                (W (σ 0) u₀ b₀ 0 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2)]
            refine Finset.sum_congr rfl fun uR _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r1 _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ u₀ : Fin m0, ∑ uR,
            (DownMPSTopK.cons S tailS).eval m' (.cons u₀ uR) *
              (RowMPO.cons W tailW).eval σ (.cons u₀ uR) (.cons b₀ bR') := by
            refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun uR _ ↦ ?_
            rw [DownMPSTopK.eval_eq, DownMPSTopK.evalVec_cons, RowMPO.eval_eq, RowMPO.evalVec_cons]
            rfl

/-- Multi-row top-$K$ sweep output with prefix type `α`. -/
structure StackTopKResult (α : Type*) (M N d : ℕ) where
  /-- Number of retained configurations (`≤ K`). -/
  kOut : ℕ
  /-- Retained `(prefix, remaining 2D grid)` configurations. -/
  strings : Fin kOut → α × (Fin (M + 1) → Fin (N + 1) → Fin d)
  /-- Exact probabilities of the retained configurations. -/
  probs : Fin kOut → ℝ

/-- Recursive multi-row sweep of Algorithm 6 (`alg:iso_topK`, lines 628–633): run Algorithm 5 on
the current top row `st`, contract its output `DownMPSTopK` with the next row MPO via
`contractTopKToRowState` (`eq:R2_K`), and recurse down the grid. -/
noncomputable def stackTopKRun (K : ℕ) {d N : ℕ} :
    ∀ {α : Type*} {M b0 : ℕ} {bRest : DimVec N},
      RowTopKState α d N b0 1 bRest →
      PEPSGrid d (N + 1) M (.cons b0 bRest) →
      StackTopKResult α M N d
  | _, 0, _, _, st, .nil =>
    let res := st.sweep K
    { kOut := res.kOut
      strings := fun m ↦ ((res.strings m).1, fun _ ↦ (res.strings m).2)
      probs := res.probs }
  | _, _ + 1, _, _, st, .cons (vMid := .cons _ _) nextRowMPO tailGrid =>
    let res := st.sweep K
    let nextState := contractTopKToRowState res.strings res.downMPS nextRowMPO
    let sub := stackTopKRun K nextState tailGrid
    { kOut := sub.kOut
      strings := fun m ↦
        let p := sub.strings m
        (p.1.1, Fin.cons p.1.2 p.2)
      probs := sub.probs }

/-- Exactness of `stackTopKRun`: distinct output strings and exact Born probabilities
`stackBornProb` for every retained configuration. -/
theorem stackTopKRun_exact (K : ℕ) {d N : ℕ} :
    ∀ {α : Type*} {M b0 : ℕ} {bRest : DimVec N}
      (st : RowTopKState α d N b0 1 bRest)
      (rest : PEPSGrid d (N + 1) M (.cons b0 bRest)),
      st.IsRightCanonical → rest.IsAllUpLeftIsometric → Function.Injective st.prefixes →
      let out := stackTopKRun K st rest
      Function.Injective out.strings ∧
      (∀ m : Fin out.kOut, ∃ k₀ : Fin st.kCount,
        (out.strings m).1 = st.prefixes k₀ ∧
        out.probs m = stackBornProb (st.branchRow k₀) rest (out.strings m).2)
  | α, 0, _, _, st, .nil, hCanon, _, hInj => by
    obtain ⟨hsw_inj, _, hsw_ex⟩ := RowTopKState.sweep_exact K st hCanon hInj
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ heq
      have heq' : (((st.sweep K).strings m₁).1, fun _ : Fin 1 ↦ ((st.sweep K).strings m₁).2) =
          (((st.sweep K).strings m₂).1, fun _ : Fin 1 ↦ ((st.sweep K).strings m₂).2) := heq
      apply hsw_inj
      exact Prod.ext (Prod.mk.inj heq').1 (congrFun (Prod.mk.inj heq').2 0)
    · intro m
      obtain ⟨k₀, hk1, hk2, _⟩ := hsw_ex m
      refine ⟨k₀, hk1, ?_⟩
      change (st.sweep K).probs m =
        stackBornProb (st.branchRow k₀) .nil (fun _ : Fin 1 ↦ ((st.sweep K).strings m).2)
      rw [hk2]
      have hmarg := stackEval_firstRow_marginal (st.branchRow k₀) .nil isAllUpLeftIsometric_nil
        ((st.sweep K).strings m).2
      rw [Fintype.sum_unique] at hmarg
      have hcons : Fin.cons ((st.sweep K).strings m).2 (default : Fin 0 → Fin (N + 1) → Fin d) =
          fun _ : Fin 1 ↦ ((st.sweep K).strings m).2 := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcons] at hmarg
      exact hmarg.symm
  | α, M + 1, b0, bRest, st, .cons (vMid := .cons b0' bRest') nextRowMPO tailGrid,
      hCanon, hIso, hInj => by
    have hTailIso : tailGrid.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).2
    obtain ⟨hsw_inj, _, hsw_ex⟩ := RowTopKState.sweep_exact K st hCanon hInj
    set res := st.sweep K
    set nextState := contractTopKToRowState res.strings res.downMPS nextRowMPO
    have hnext_inj : Function.Injective nextState.prefixes := by
      intro m₁ m₂ heq
      have h1 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₁
      have h2 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₂
      rw [h1, h2] at heq
      have hc := hsw_inj heq
      exact Fin.ext (by simpa using congrArg Fin.val hc)
    obtain ⟨hsub_inj, hsub_ex⟩ :=
      stackTopKRun_exact K nextState tailGrid
        (contractTopKToRowState_isRightCanonical _ _ _) hTailIso hnext_inj
    have hrun : stackTopKRun K st (.cons nextRowMPO tailGrid) =
        { kOut := (stackTopKRun K nextState tailGrid).kOut
          strings := fun m ↦
            let p := (stackTopKRun K nextState tailGrid).strings m
            (p.1.1, Fin.cons p.1.2 p.2)
          probs := (stackTopKRun K nextState tailGrid).probs } := rfl
    dsimp only
    rw [hrun]
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ heq
      dsimp only at heq
      apply hsub_inj
      have h1 := (Prod.mk.inj heq).1
      have h2 : ((stackTopKRun K nextState tailGrid).strings m₁).1.2 =
          ((stackTopKRun K nextState tailGrid).strings m₂).1.2 := by
        simpa using congrFun (Prod.mk.inj heq).2 0
      have h3 : ((stackTopKRun K nextState tailGrid).strings m₁).2 =
          ((stackTopKRun K nextState tailGrid).strings m₂).2 := by
        funext i
        simpa using congrFun (Prod.mk.inj heq).2 i.succ
      exact Prod.ext (Prod.ext h1 h2) h3
    · intro m
      obtain ⟨mMid, hm_pref, hm_prob⟩ := hsub_ex m
      let midCast : Fin res.kOut :=
        Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO) mMid
      obtain ⟨k₀, hk1, _, hk_eval⟩ := hsw_ex midCast
      have hpref_eq : ((stackTopKRun K nextState tailGrid).strings m).1 = res.strings midCast := by
        rw [hm_pref]
        exact contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO mMid
      refine ⟨k₀, ?_, ?_⟩
      · change ((stackTopKRun K nextState tailGrid).strings m).1.1 = st.prefixes k₀
        rw [hpref_eq]
        exact hk1
      · change (stackTopKRun K nextState tailGrid).probs m =
          stackBornProb (st.branchRow k₀) (.cons nextRowMPO tailGrid)
            (Fin.cons ((stackTopKRun K nextState tailGrid).strings m).1.2
              ((stackTopKRun K nextState tailGrid).strings m).2)
        rw [hm_prob]
        set σtail := ((stackTopKRun K nextState tailGrid).strings m).2
        have hrow0 : ((stackTopKRun K nextState tailGrid).strings m).1.2 =
            (res.strings midCast).2 := congrArg Prod.snd hpref_eq
        rw [hrow0, stackBornProb_eq, stackBornProb_eq]
        congr 2
        rw [stackEval_eq, stackEval_eq]
        have h0 : (Fin.cons (res.strings midCast).2 σtail :
            Fin (M + 2) → Fin (N + 1) → Fin d) 0 = (res.strings midCast).2 := rfl
        have hcomp : ((Fin.cons (res.strings midCast).2 σtail :
            Fin (M + 2) → Fin (N + 1) → Fin d) ∘ Fin.succ) = σtail := by
          funext i; simp
        rw [h0, hcomp]
        calc
          ∑ b : BondIdx (.cons b0' bRest'),
              (nextState.branchRow mMid).eval (σtail 0) b *
                tailGrid.evalVec (σtail ∘ Fin.succ) b
              = ∑ b : BondIdx (.cons b0' bRest'),
                  (∑ u : BondIdx (.cons b0 bRest),
                    res.downMPS.eval midCast u * nextRowMPO.eval (σtail 0) u b) *
                    tailGrid.evalVec (σtail ∘ Fin.succ) b := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [contractTopKToRowState_eval]
          _ = ∑ u : BondIdx (.cons b0 bRest),
                res.downMPS.eval midCast u *
                  ∑ b : BondIdx (.cons b0' bRest'),
                    nextRowMPO.eval (σtail 0) u b * tailGrid.evalVec (σtail ∘ Fin.succ) b := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ u : BondIdx (.cons b0 bRest),
                (st.branchRow k₀).eval (res.strings midCast).2 u *
                  (PEPSGrid.cons nextRowMPO tailGrid).evalVec σtail u := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [DownMPSTopK.eval_eq, hk_eval u 0, RowMPS.eval_eq, evalVec_cons]

/-- Complete support recovery of `stackTopKRun`: if the total number of positive-weight pairs
`(k₀, σ)` across the 2D stack is at most `K`, then every such `(k₀, σ)` is recovered. -/
theorem stackTopKRun_recovers_support (K : ℕ) {d N : ℕ} :
    ∀ {α : Type*} {M b0 : ℕ} {bRest : DimVec N}
      (st : RowTopKState α d N b0 1 bRest)
      (rest : PEPSGrid d (N + 1) M (.cons b0 bRest)),
      st.IsRightCanonical → rest.IsAllUpLeftIsometric → Function.Injective st.prefixes →
      (Finset.univ.filter fun p : Fin st.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
        0 < stackBornProb (st.branchRow p.1) rest p.2).card ≤ K →
      ∀ (k₀ : Fin st.kCount) (σ : Fin (M + 1) → Fin (N + 1) → Fin d),
        0 < stackBornProb (st.branchRow k₀) rest σ →
        ∃ m : Fin (stackTopKRun K st rest).kOut,
          (stackTopKRun K st rest).strings m = (st.prefixes k₀, σ)
  | α, 0, _, _, st, .nil, hCanon, _, _, hCard, k₀, σ, hpos => by
    have hrow_eq : ∀ (k : Fin st.kCount) (r : Fin (N + 1) → Fin d),
        (st.branchRow k).rowProb r =
          stackBornProb (st.branchRow k) (PEPSGrid.nil : PEPSGrid d (N + 1) 0 (.cons 1 (ones N)))
            (fun _ : Fin 1 ↦ r) := by
      intro k r
      have hmarg := stackEval_firstRow_marginal (st.branchRow k)
        (PEPSGrid.nil : PEPSGrid d (N + 1) 0 (.cons 1 (ones N))) isAllUpLeftIsometric_nil r
      rw [Fintype.sum_unique] at hmarg
      have hcons : Fin.cons r (default : Fin 0 → Fin (N + 1) → Fin d) = fun _ : Fin 1 ↦ r := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcons] at hmarg
      exact hmarg.symm
    have hrow_card :
        (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
          0 < (st.branchRow p.1).rowProb p.2).card ≤ K := by
      let e : (Fin st.kCount × (Fin (N + 1) → Fin d)) ≃
          (Fin st.kCount × (Fin 1 → Fin (N + 1) → Fin d)) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin (N + 1) → Fin d)).symm
      have heq_card :
          (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
              0 < (st.branchRow p.1).rowProb p.2).card =
            (Finset.univ.filter fun p : Fin st.kCount × (Fin 1 → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (st.branchRow p.1)
                (PEPSGrid.nil : PEPSGrid d (N + 1) 0 (.cons 1 (ones N))) p.2).card := by
        refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hrow_eq p.1 p.2) ▸ hp
        · intro p₁ _ p₂ _ h; exact e.injective h
        · intro q hq
          refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have heq : (fun _ : Fin 1 ↦ q.2 0) = q.2 := funext fun i ↦ by rw [Fin.eq_zero i]
          change 0 < (st.branchRow q.1).rowProb (q.2 0)
          rw [hrow_eq q.1 (q.2 0), heq]
          exact hq
      rw [heq_card]
      exact hCard
    have hσ_eq : (fun _ : Fin 1 ↦ σ 0) = σ := funext fun i ↦ by rw [Fin.eq_zero i]
    have hpos0 : 0 < (st.branchRow k₀).rowProb (σ 0) := by
      rw [hrow_eq, hσ_eq]
      exact hpos
    obtain ⟨m, hm⟩ := RowTopKState.sweep_recovers_support K st hCanon hrow_card k₀ (σ 0) hpos0
    refine ⟨m, ?_⟩
    change (((st.sweep K).strings m).1, fun _ ↦ ((st.sweep K).strings m).2) = (st.prefixes k₀, σ)
    rw [hm, hσ_eq]
  | α, M + 1, b0, bRest, st, .cons (vMid := .cons b0' bRest') nextRowMPO tailGrid,
      hCanon, hIso, hInj, hCard, k₀, σ, hpos => by
    have hTailIso : tailGrid.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).2
    have hrow_card :
        (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
          0 < (st.branchRow p.1).rowProb p.2).card ≤ K := by
      have hstep_le := card_pos_le_of_sum_pos
        (f := fun (p : Fin st.kCount × (Fin (N + 1) → Fin d))
            (σ' : Fin (M + 1) → Fin (N + 1) → Fin d) ↦
          stackBornProb (st.branchRow p.1) (.cons nextRowMPO tailGrid) (Fin.cons p.2 σ'))
      have hcard1 :
          (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
              0 < (st.branchRow p.1).rowProb p.2).card =
            (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
              0 < ∑ σ' : Fin (M + 1) → Fin (N + 1) → Fin d,
                stackBornProb (st.branchRow p.1) (.cons nextRowMPO tailGrid)
                  (Fin.cons p.2 σ')).card := by
        congr 1; ext p
        simp [stackEval_firstRow_marginal (st.branchRow p.1) (.cons nextRowMPO tailGrid) hIso]
      have hcard2 :
          (Finset.univ.filter fun q :
              (Fin st.kCount × (Fin (N + 1) → Fin d)) × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (st.branchRow q.1.1) (.cons nextRowMPO tailGrid)
                (Fin.cons q.1.2 q.2)).card =
            (Finset.univ.filter fun p :
              Fin st.kCount × (Fin (M + 2) → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (st.branchRow p.1) (.cons nextRowMPO tailGrid) p.2).card := by
        let e : ((Fin st.kCount × (Fin (N + 1) → Fin d)) ×
            (Fin (M + 1) → Fin (N + 1) → Fin d)) ≃
            (Fin st.kCount × (Fin (M + 2) → Fin (N + 1) → Fin d)) :=
          (Equiv.prodAssoc _ _ _).trans
            (Equiv.prodCongr (Equiv.refl _)
              (Fin.consEquiv fun _ : Fin (M + 2) ↦ Fin (N + 1) → Fin d))
        refine Finset.card_bij (fun q _ ↦ e q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
        · intro q₁ _ q₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hcons : Fin.cons (p.2 0) (p.2 ∘ Fin.succ) = p.2 := by
            funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          simpa [e, hcons] using hp
      have hCard' :
          (Finset.univ.filter fun p :
            Fin st.kCount × (Fin (M + 2) → Fin (N + 1) → Fin d) ↦
            0 < stackBornProb (st.branchRow p.1) (.cons nextRowMPO tailGrid) p.2).card ≤ K := hCard
      omega
    obtain ⟨hsw_inj, _, hsw_ex⟩ := RowTopKState.sweep_exact K st hCanon hInj
    set res := st.sweep K
    set nextState := contractTopKToRowState res.strings res.downMPS nextRowMPO
    have hnext_inj : Function.Injective nextState.prefixes := by
      intro m₁ m₂ heq
      have h1 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₁
      have h2 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₂
      rw [h1, h2] at heq
      have hc := hsw_inj heq
      exact Fin.ext (by simpa using congrArg Fin.val hc)
    have hbridge : ∀ (mMid : Fin nextState.kCount) (σtail : Fin (M + 1) → Fin (N + 1) → Fin d),
        ∃ k : Fin st.kCount,
          nextState.prefixes mMid =
            (st.prefixes k,
              (res.strings
                (Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO)
                  mMid)).2) ∧
          stackBornProb (nextState.branchRow mMid) tailGrid σtail =
            stackBornProb (st.branchRow k) (.cons nextRowMPO tailGrid)
              (Fin.cons
                (res.strings
                  (Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO)
                    mMid)).2 σtail) := by
      intro mMid σtail
      let midCast : Fin res.kOut :=
        Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO) mMid
      obtain ⟨k, hk1, _, hk_eval⟩ := hsw_ex midCast
      refine ⟨k, ?_, ?_⟩
      · rw [contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO mMid]
        exact Prod.ext hk1 rfl
      · rw [stackBornProb_eq, stackBornProb_eq]
        congr 2
        rw [stackEval_eq, stackEval_eq]
        have h0 : (Fin.cons (res.strings midCast).2 σtail :
            Fin (M + 2) → Fin (N + 1) → Fin d) 0 = (res.strings midCast).2 := rfl
        have hcomp : ((Fin.cons (res.strings midCast).2 σtail :
            Fin (M + 2) → Fin (N + 1) → Fin d) ∘ Fin.succ) = σtail := by
          funext i; simp
        rw [h0, hcomp]
        calc
          ∑ b : BondIdx (.cons b0' bRest'),
              (nextState.branchRow mMid).eval (σtail 0) b *
                tailGrid.evalVec (σtail ∘ Fin.succ) b
              = ∑ b : BondIdx (.cons b0' bRest'),
                  (∑ u : BondIdx (.cons b0 bRest),
                    res.downMPS.eval midCast u * nextRowMPO.eval (σtail 0) u b) *
                    tailGrid.evalVec (σtail ∘ Fin.succ) b := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [contractTopKToRowState_eval]
          _ = ∑ u : BondIdx (.cons b0 bRest),
                res.downMPS.eval midCast u *
                  ∑ b : BondIdx (.cons b0' bRest'),
                    nextRowMPO.eval (σtail 0) u b * tailGrid.evalVec (σtail ∘ Fin.succ) b := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ u : BondIdx (.cons b0 bRest),
                (st.branchRow k).eval (res.strings midCast).2 u *
                  (PEPSGrid.cons nextRowMPO tailGrid).evalVec σtail u := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [DownMPSTopK.eval_eq, hk_eval u 0, RowMPS.eval_eq, evalVec_cons]
    have hnext_card :
        (Finset.univ.filter fun p : Fin nextState.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
          0 < stackBornProb (nextState.branchRow p.1) tailGrid p.2).card ≤ K := by
      let fK : Fin nextState.kCount → Fin st.kCount := fun mMid ↦
        Classical.choose (hsw_ex (Fin.cast (contractTopKToRowState_kCount _ _ _) mMid))
      have hfK : ∀ mMid,
          (res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) mMid)).1 =
            st.prefixes (fK mMid) := fun mMid ↦
        (Classical.choose_spec (hsw_ex (Fin.cast (contractTopKToRowState_kCount _ _ _) mMid))).1
      let inj : Fin nextState.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) →
          Fin st.kCount × (Fin (M + 2) → Fin (N + 1) → Fin d) :=
        fun p ↦ (fK p.1,
          Fin.cons (res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) p.1)).2 p.2)
      have hinj : Function.Injective inj := by
        intro p₁ p₂ heq
        simp only [inj] at heq
        have h1 := (Prod.mk.inj heq).1
        have h2 : (res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) p₁.1)).2 =
            (res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) p₂.1)).2 := by
          simpa using congrFun (Prod.mk.inj heq).2 0
        have h3 : p₁.2 = p₂.2 := by
          funext i
          simpa using congrFun (Prod.mk.inj heq).2 i.succ
        have hstr : res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) p₁.1) =
            res.strings (Fin.cast (contractTopKToRowState_kCount _ _ _) p₂.1) :=
          Prod.ext (by rw [hfK, hfK, h1]) h2
        have hc := hsw_inj hstr
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hc)) h3
      have hle :
          (Finset.univ.filter fun p : Fin nextState.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (nextState.branchRow p.1) tailGrid p.2).card ≤
            (Finset.univ.filter fun p : Fin st.kCount × (Fin (M + 2) → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (st.branchRow p.1) (.cons nextRowMPO tailGrid) p.2).card := by
        refine Finset.card_le_card_of_injOn inj ?_ (fun _ _ _ _ h ↦ hinj h)
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨k, hpk, hprob⟩ := hbridge p.1 p.2
        have hk_eq : k = fK p.1 := by
          apply hInj
          have h1 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO p.1
          rw [h1] at hpk
          have hf1 := (Prod.mk.inj hpk).1
          rw [← hf1, hfK p.1]
        dsimp only [inj]
        rw [← hk_eq, ← hprob]
        exact hp
      exact hle.trans hCard
    have hcons_σ : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hpos0 : 0 < (st.branchRow k₀).rowProb (σ 0) := by
      rw [← stackEval_firstRow_marginal (st.branchRow k₀) (.cons nextRowMPO tailGrid) hIso (σ 0)]
      have hle := Finset.single_le_sum
        (f := fun σ' ↦ stackBornProb (st.branchRow k₀) (.cons nextRowMPO tailGrid)
          (Fin.cons (σ 0) σ'))
        (fun _ _ ↦ stackBornProb_nonneg _ _ _) (Finset.mem_univ (σ ∘ Fin.succ))
      rw [hcons_σ] at hle
      exact lt_of_lt_of_le hpos hle
    obtain ⟨m₀, hm₀⟩ := RowTopKState.sweep_recovers_support K st hCanon hrow_card k₀ (σ 0) hpos0
    let m₀' : Fin nextState.kCount :=
      Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO).symm m₀
    have hm₀_pos : 0 < stackBornProb (nextState.branchRow m₀') tailGrid (σ ∘ Fin.succ) := by
      obtain ⟨k, hpk, hprob⟩ := hbridge m₀' (σ ∘ Fin.succ)
      have hcast :
          Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO) m₀' = m₀ := by
        simp [m₀']
      have hk_eq : k = k₀ := by
        apply hInj
        have h1 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₀'
        rw [h1, hcast, hm₀] at hpk
        exact (congrArg Prod.fst hpk).symm
      rw [hprob, hcast, hm₀, hk_eq, hcons_σ]
      exact hpos
    obtain ⟨m, hm⟩ := stackTopKRun_recovers_support K nextState tailGrid
      (contractTopKToRowState_isRightCanonical _ _ _) hTailIso hnext_inj hnext_card
      m₀' (σ ∘ Fin.succ) hm₀_pos
    refine ⟨m, ?_⟩
    change (((stackTopKRun K nextState tailGrid).strings m).1.1,
      Fin.cons ((stackTopKRun K nextState tailGrid).strings m).1.2
        ((stackTopKRun K nextState tailGrid).strings m).2) = (st.prefixes k₀, σ)
    rw [hm]
    have h1 := contractTopKToRowState_prefixes res.strings res.downMPS nextRowMPO m₀'
    have hcast :
        Fin.cast (contractTopKToRowState_kCount res.strings res.downMPS nextRowMPO) m₀' = m₀ := by
      simp [m₀']
    rw [h1, hcast, hm₀, hcons_σ]

private abbrev isoTopKInitState {N d b0 bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin 1 → Fin b0 → Matrix (Fin 1) (Fin bR) ℂ)
    (tail0 : RowMPO d (DimVec.ones N) bRest bR) :
    RowTopKState Unit d N b0 1 bRest :=
  { kCount := 1
    bR := bR
    prefixes := fun _ ↦ ()
    head := fun _ σ b ↦ head σ 0 b
    tail := RowMPS.ofTopRowMPO tail0 }

private lemma isoTopKInitState_isRightCanonical {N d b0 bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin 1 → Fin b0 → Matrix (Fin 1) (Fin bR) ℂ)
    (tail0 : RowMPO d (DimVec.ones N) bRest bR)
    (hTail : tail0.IsAllUpLeftIsometric) :
    (isoTopKInitState head tail0).IsRightCanonical :=
  (RowTopKState.isRightCanonical_iff _).mpr
    (RowMPS.ofTopRowMPO_isAllRightDownIsometric tail0 hTail)

/-- **Algorithm 6 (`alg:iso_topK`, lines 616–635)**: deterministic greedy top-$K$ search on a closed
`(M + 1) × (N + 1)` 2D isoTNS `g : PEPS (M + 1) (N + 1) d`. -/
noncomputable def isoTopKRun {M N d : ℕ} (K : ℕ) :
    PEPS (M + 1) (N + 1) d → TopKResult M N d
  | .cons (.cons head tail0) rest =>
    let out := stackTopKRun K (isoTopKInitState head tail0) rest
    { kOut := out.kOut
      strings := fun m ↦ (out.strings m).2
      probs := out.probs }

/-- **Distinctness of Algorithm 6 output configurations**: all configurations returned by
`g.isoTopKRun K` are pairwise distinct whenever `g.IsIsoTNS`. -/
theorem isoTopKRun_injective {M N d : ℕ} (K : ℕ) :
    ∀ (g : PEPS (M + 1) (N + 1) d), g.IsIsoTNS → Function.Injective (g.isoTopKRun K).strings
  | .cons (.cons head tail0) rest, hIso => by
    have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
    let initState := isoTopKInitState head tail0
    have hCanon := isoTopKInitState_isRightCanonical head tail0 hPair.1
    have hInj : Function.Injective initState.prefixes := fun a b _ ↦ Subsingleton.elim a b
    obtain ⟨hOutInj, _⟩ := stackTopKRun_exact K initState rest hCanon hPair.2 hInj
    intro m₁ m₂ heq
    exact hOutInj (Prod.ext rfl heq)

/-- **Exact Born probabilities of Algorithm 6 (`alg:iso_topK`)**: when MPO-MPS contractions are
exact, every configuration returned by `g.isoTopKRun K` has exact Born probability
`g.bornProb (strings m)`. -/
theorem isoTopKRun_probs_eq {M N d : ℕ} (K : ℕ) :
    ∀ (g : PEPS (M + 1) (N + 1) d), g.IsIsoTNS →
      ∀ m : Fin (g.isoTopKRun K).kOut,
        (g.isoTopKRun K).probs m = g.bornProb ((g.isoTopKRun K).strings m)
  | .cons (.cons head tail0) rest, hIso, m => by
    let g' : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
    have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
    let initState := isoTopKInitState head tail0
    have hCanon := isoTopKInitState_isRightCanonical head tail0 hPair.1
    have hInj : Function.Injective initState.prefixes := fun a b _ ↦ Subsingleton.elim a b
    obtain ⟨_, hOutEx⟩ := stackTopKRun_exact K initState rest hCanon hPair.2 hInj
    obtain ⟨k₀, _, hprob⟩ := hOutEx m
    have hbranch : initState.branchRow k₀ = RowMPS.ofTopRowMPO (.cons head tail0) := by
      rw [RowTopKState.branchRow_eq, RowMPS.ofTopRowMPO_cons]
    change (stackTopKRun K initState rest).probs m =
      g'.bornProb ((stackTopKRun K initState rest).strings m).2
    rw [hprob, hbranch, bornProb_eq g', stackBornProb_eq]
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (eval_eq_stackEval (.cons head tail0) rest _).symm

/-- **Complete support recovery of Algorithm 6 (`alg:iso_topK`)**: if a 2D isoTNS `g` has at most
`K` configurations of strictly positive Born probability, then `g.isoTopKRun K` recovers EVERY
positive-probability configuration, and the retained probabilities sum to `‖g.state‖²`. -/
theorem isoTopKRun_recovers_support {M N d : ℕ} (K : ℕ) :
    ∀ (g : PEPS (M + 1) (N + 1) d), g.IsIsoTNS →
      (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦
        0 < g.bornProb σ).card ≤ K →
      (∀ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
        0 < g.bornProb σ → ∃ m : Fin (g.isoTopKRun K).kOut, (g.isoTopKRun K).strings m = σ) ∧
      (∑ m : Fin (g.isoTopKRun K).kOut, (g.isoTopKRun K).probs m = ‖g.state‖ ^ 2)
  | .cons (.cons head tail0) rest, hIso, hCard => by
    let g' : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
    change (∀ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
        0 < g'.bornProb σ → ∃ m : Fin (g'.isoTopKRun K).kOut, (g'.isoTopKRun K).strings m = σ) ∧
      (∑ m : Fin (g'.isoTopKRun K).kOut, (g'.isoTopKRun K).probs m = ‖g'.state‖ ^ 2)
    have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
    let initState := isoTopKInitState head tail0
    have hCanon := isoTopKInitState_isRightCanonical head tail0 hPair.1
    have hInj : Function.Injective initState.prefixes := fun a b _ ↦ Subsingleton.elim a b
    have hbp_eq : ∀ (k : Fin initState.kCount) (σ : Fin (M + 1) → Fin (N + 1) → Fin d),
        stackBornProb (initState.branchRow k) rest σ = g'.bornProb σ := by
      intro k σ
      have hbranch : initState.branchRow k = RowMPS.ofTopRowMPO (.cons head tail0) := by
        rw [RowTopKState.branchRow_eq, RowMPS.ofTopRowMPO_cons]
      rw [hbranch, bornProb_eq g', stackBornProb_eq]
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (eval_eq_stackEval (.cons head tail0) rest σ).symm
    have hst_card :
        (Finset.univ.filter fun p : Fin initState.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
          0 < stackBornProb (initState.branchRow p.1) rest p.2).card ≤ K := by
      let e : (Fin 1 × (Fin (M + 1) → Fin (N + 1) → Fin d)) ≃
          (Fin (M + 1) → Fin (N + 1) → Fin d) := Equiv.uniqueProd _ _
      have heq_card :
          (Finset.univ.filter fun p : Fin initState.kCount × (Fin (M + 1) → Fin (N + 1) → Fin d) ↦
              0 < stackBornProb (initState.branchRow p.1) rest p.2).card =
            (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦
              0 < g'.bornProb σ).card := by
        refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hbp_eq p.1 p.2) ▸ hp
        · intro p₁ _ p₂ _ h; exact e.injective h
        · intro σ hσ
          refine ⟨e.symm σ, ?_, e.apply_symm_apply σ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          simpa [e, hbp_eq] using hσ
      rw [heq_card]
      exact hCard
    have hrec : ∀ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
        0 < g'.bornProb σ →
        ∃ m : Fin (g'.isoTopKRun K).kOut, (g'.isoTopKRun K).strings m = σ := by
      intro σ hpos
      have hpos' : 0 < stackBornProb (initState.branchRow 0) rest σ := by
        rw [hbp_eq]; exact hpos
      obtain ⟨m, hm⟩ :=
        stackTopKRun_recovers_support K initState rest hCanon hPair.2 hInj hst_card 0 σ hpos'
      exact ⟨m, congrArg Prod.snd hm⟩
    refine ⟨hrec, ?_⟩
    have hinj := isoTopKRun_injective K g' hIso
    have hprobs := isoTopKRun_probs_eq K g' hIso
    simp_rw [hprobs]
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_eq :
        ∑ m : Fin (g'.isoTopKRun K).kOut, g'.bornProb ((g'.isoTopKRun K).strings m) =
          ∑ σ ∈ Finset.univ.image (g'.isoTopKRun K).strings, g'.bornProb σ := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    rw [hsum_eq]
    symm
    have hsub : Finset.univ.image (g'.isoTopKRun K).strings ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ σ ∈ Finset.univ \ Finset.univ.image (g'.isoTopKRun K).strings,
        ‖g'.state.ofLp σ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hnotmem : σ ∉ Finset.univ.image (g'.isoTopKRun K).strings :=
        (Finset.mem_sdiff.mp hσ).2
      have hbp0 : g'.bornProb σ = 0 := by
        by_contra hne
        have hpos : 0 < g'.bornProb σ :=
          lt_of_le_of_ne (by rw [bornProb_eq]; exact sq_nonneg _) (Ne.symm hne)
        obtain ⟨m, hm⟩ := hrec σ hpos
        exact hnotmem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
      simpa [state_apply, bornProb_eq] using hbp0
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [state_apply, bornProb_eq]

end PEPSGrid

end Papers.arxiv_2602_02245

end
