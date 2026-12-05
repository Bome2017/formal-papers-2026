module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import «Papers».arxiv_2605_26896.InternalBooleanSemantics

/-!
# Internal Boolean-Valued Model Laws, `bvEvalM`, and Maximum Principle Identity

Internal Boolean-valued model equivalence and extensionality axioms (`Def Booleanvaluedmodeldef` /
`Prop` L281–288), invariance under `retractName`, inductive formula evaluation `bvEvalM`,
quantifier equivalence between `M^B_fun` and `V^B`, and `Lemma pricipiodomaximo` (`L596–610`)
inside any transitive `ZF` model `M` equipped with an `M`-complete Boolean algebra
`(bSet, leB, bZero, bOne)` (Smykalla and Mariano, *Relating forcing relations*, `arXiv:2605.26896`,
dated 2026-05-26).

## Main declarations

- `bvEqM_symm`, `bvEqM_refl`, `bvEqM_trans`, `bvMemM_congr`, `bvEqM_eq_bInf_bBihimp`:
  equivalence-relation and extensionality axioms for `bvEqM` and `bvMemM` inside `M`.
- `bvEqM_retractName_eq_bOne`: invariance of internal equality under `retractName`.
- `bvEvalM`, `bvEvalM_mem_bSet`, `bvEvalM_congr`, `isDef_bvEvalM`, `bvEvalM_all_eq_pName`:
  inductive Boolean truth evaluation `‖φ(u⃗)‖_B` inside `M` and agreement of `M^B_fun` and `V^B`
  quantification.
- `bvMemM_maxPrinciple`, `maxPrinciple_iSup`: internal and `BVSet` proofs of
  `Lemma pricipiodomaximo` (`⋁_t u(t) = ⋁_t ‖t ∈ u‖`).

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, L233–288, L596–610):
  - `Def
ef{Booleanvaluedmodeldef}` & `Def
ef{BooleanValuesForV^B}` & `Prop` (L281–288):
    `bvEqM`, `bvMemM`, `bvEqM_refl`, `bvEqM_symm`, `bvEqM_trans`, `bvMemM_congr`, `bvEvalM`.
  - `Lemma
ef{pricipiodomaximo}` (L596–610): `maxPrinciple_iSup`, `bvMemM_maxPrinciple`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u


/-! ### 3. Internal Boolean-Valued Model Laws, `bvEvalM`, and `Lemma pricipiodomaximo` -/

private theorem bvEqM_symm_aux {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, k.1 = true →
      k.2.1 ∈ M → k.2.2 ∈ M →
      bvEqM bSet leB bZero bOne k.2.1 k.2.2 = bvEqM bSet leB bZero bOne k.2.2 k.2.1 := by
  intro k
  induction k using wf_atomicRel.induction with
  | h k _ =>
    rcases k with ⟨_ | _, x, y⟩
    · intro h; cases h
    · intro _ hx hy
      rw [bvEqM_unfold, bvEqM_unfold]
      have hlM := sep_bvHalfEq_mem hM hB hx hy
      have hrM := sep_bvHalfEq_mem hM hB hy hx
      exact bMul_comm hB hM (bInf_mem hB hM hlM ZFSet.sep_subset)
        (bInf_mem hB hM hrM ZFSet.sep_subset)

theorem bvEqM_symm {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    bvEqM bSet leB bZero bOne x y = bvEqM bSet leB bZero bOne y x :=
  bvEqM_symm_aux hM hB (true, x, y) rfl hx hy

theorem bvEqM_refl {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ x ∈ M, bvEqM bSet leB bZero bOne x x = bOne := by
  let htr := hM.isTransitiveClass
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hxM
    rw [bvEqM_unfold]
    have half_one : bInf bSet leB bOne (bSet.sep fun b ↦ ∃ t s : ZFSet.{u},
        ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
          b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t x)) = bOne := by
      have hSM := sep_bvHalfEq_mem hM hB hxM hxM
      refine hB.2.2.2.2.2.1 _ (bInf_mem hB hM hSM ZFSet.sep_subset) _ hB.2.2.2.1
        (hB.2.2.2.2.1.2.2.2.2 _ (bInf_mem hB hM hSM ZFSet.sep_subset))
        (le_bInf hB hM hSM ZFSet.sep_subset hB.2.2.2.1 fun b hb ↦ ?_)
      obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hts)
      have hmemB := bvMemM_mem_bSet hM hB htM hxM
      rw [← bMul_le_iff_le_bHimp hB hM hs hB.2.2.2.1 hmemB, bMul_bOne hB hM hs]
      rw [bvMemM_unfold]
      have hSM' := sep_bvMemM_mem hM hB htM hxM
      refine bLe_trans hB hs (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs)
        (bSup_mem hB hSM' ZFSet.sep_subset) ?_
        (le_bSup hB hSM' ZFSet.sep_subset (ZFSet.mem_sep.mpr
          ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs, t, s, hts, hs, rfl⟩))
      rw [ih t (ZFSet.rank_lt_of_pair_mem hts) htM, bOne_bMul hB hM hs]
      exact hB.2.2.2.2.1.2.2.1 s hs
    rw [half_one, bMul_bOne hB hM hB.2.2.2.1]

theorem bMul_bvEqM_le_bvMemM_left {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (htrans : ∀ x x' y : ZFSet.{u}, x ∈ M → x' ∈ M → y ∈ M →
      ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
        (bvEqM bSet leB bZero bOne x' y)) (bvEqM bSet leB bZero bOne x y) ∈ leB)
    {x x' y : ZFSet.{u}} (hx : x ∈ M) (hx' : x' ∈ M) (hy : y ∈ M) :
    ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
      (bvMemM bSet leB bZero bOne x' y)) (bvMemM bSet leB bZero bOne x y) ∈ leB := by
  let htr := hM.isTransitiveClass
  have hSM' := sep_bvMemM_mem hM hB hx' hy
  have hSM := sep_bvMemM_mem hM hB hx hy
  obtain ⟨haSM, hmul⟩ := bMul_bSup_eq hB hM (bvEqM_mem_bSet hM hB hx hx') hSM' ZFSet.sep_subset
  rw [bvMemM_unfold (x := x') (y := y), hmul]
  refine bSup_le hB haSM ZFSet.sep_subset (bvMemM_mem_bSet hM hB hx hy) fun z hz ↦ ?_
  obtain ⟨_, b', hb'S, rfl⟩ := ZFSet.mem_sep.mp hz
  obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb'S
  have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hy hts)
  have hmul_assoc : bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
      (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x' t) s) =
      bMul bSet leB bOne (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
        (bvEqM bSet leB bZero bOne x' t)) s :=
    (bMul_assoc hB hM (bvEqM_mem_bSet hM hB hx hx')
      (bvEqM_mem_bSet hM hB hx' htM) hs).symm
  rw [hmul_assoc]
  refine bLe_trans hB
    (bMul_mem hB hM (bMul_mem hB hM (bvEqM_mem_bSet hM hB hx hx')
      (bvEqM_mem_bSet hM hB hx' htM)) hs)
    (bMul_mem hB hM (bvEqM_mem_bSet hM hB hx htM) hs)
    (bvMemM_mem_bSet hM hB hx hy)
    (bMul_le_bMul hB hM (bMul_mem hB hM (bvEqM_mem_bSet hM hB hx hx')
      (bvEqM_mem_bSet hM hB hx' htM)) (bvEqM_mem_bSet hM hB hx htM) hs hs
      (htrans x x' t hx hx' htM) (hB.2.2.2.2.1.2.2.1 s hs)) ?_
  rw [bvMemM_unfold]
  exact le_bSup hB hSM ZFSet.sep_subset
    (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB hx htM) hs, t, s, hts, hs, rfl⟩)

theorem bvEqM_trans_and_congr {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    (∀ x y z : ZFSet.{u}, x ∈ M → y ∈ M → z ∈ M →
      ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x y)
        (bvEqM bSet leB bZero bOne y z)) (bvEqM bSet leB bZero bOne x z) ∈ leB) ∧
    (∀ x x' y : ZFSet.{u}, x ∈ M → x' ∈ M → y ∈ M →
      ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
        (bvMemM bSet leB bZero bOne x' y)) (bvMemM bSet leB bZero bOne x y) ∈ leB) := by
  let htr := hM.isTransitiveClass
  have htrans : ∀ x y z : ZFSet.{u}, x ∈ M → y ∈ M → z ∈ M →
      ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x y)
        (bvEqM bSet leB bZero bOne y z)) (bvEqM bSet leB bZero bOne x z) ∈ leB := by
    have half_trans : ∀ a b c : ZFSet.{u}, a ∈ M → b ∈ M → c ∈ M →
        (∀ t s, ZFSet.pair t s ∈ a → ∀ u v, t ∈ M → u ∈ M → v ∈ M →
          ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne t u)
            (bvEqM bSet leB bZero bOne u v)) (bvEqM bSet leB bZero bOne t v) ∈ leB) →
        ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne a b)
          (bvEqM bSet leB bZero bOne b c))
          (bInf bSet leB bOne (bSet.sep fun w ↦ ∃ t s : ZFSet.{u},
            ZFSet.pair t s ∈ a ∧ s ∈ bSet ∧
              w = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t c))) ∈ leB := by
      intro a b c ha hb hc hsub
      have habB := bvEqM_mem_bSet hM hB ha hb
      have hbcB := bvEqM_mem_bSet hM hB hb hc
      have hSM := sep_bvHalfEq_mem hM hB ha hc
      refine le_bInf hB hM hSM ZFSet.sep_subset (bMul_mem hB hM habB hbcB) fun w hw ↦ ?_
      obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hw
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem ha hts)
      have htcB := bvMemM_mem_bSet hM hB htM hc
      rw [← bMul_le_iff_le_bHimp hB hM hs (bMul_mem hB hM habB hbcB) htcB]
      have h1 : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne a b) s)
          (bvMemM bSet leB bZero bOne t b) ∈ leB := by
        have hab_le_left : ZFSet.pair (bvEqM bSet leB bZero bOne a b)
            (bInf bSet leB bOne (bSet.sep fun w' ↦ ∃ t' s' : ZFSet.{u},
              ZFSet.pair t' s' ∈ a ∧ s' ∈ bSet ∧
                w' = bHimp bSet leB bZero bOne s' (bvMemM bSet leB bZero bOne t' b))) ∈ leB := by
          rw [bvEqM_unfold]
          have hS1 := sep_bvHalfEq_mem hM hB ha hb
          have hS2 := sep_bvHalfEq_mem hM hB hb ha
          exact bMul_le_left hB hM (bInf_mem hB hM hS1 ZFSet.sep_subset)
            (bInf_mem hB hM hS2 ZFSet.sep_subset)
        have hinf_le := bInf_le hB hM (sep_bvHalfEq_mem hM hB ha hb) ZFSet.sep_subset
          (ZFSet.mem_sep.mpr ⟨bHimp_mem hB hM hs (bvMemM_mem_bSet hM hB htM hb),
            t, s, hts, hs, rfl⟩)
        have hab_himp := bLe_trans hB habB
          (bInf_mem hB hM (sep_bvHalfEq_mem hM hB ha hb) ZFSet.sep_subset)
          (bHimp_mem hB hM hs (bvMemM_mem_bSet hM hB htM hb)) hab_le_left hinf_le
        rw [bMul_comm hB hM habB hs]
        exact (bMul_le_iff_le_bHimp hB hM hs habB (bvMemM_mem_bSet hM hB htM hb)).mpr hab_himp
      have h2 : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne b c)
          (bvMemM bSet leB bZero bOne t b)) (bvMemM bSet leB bZero bOne t c) ∈ leB := by
        have hSbc := sep_bvMemM_mem hM hB htM hb
        have hStc := sep_bvMemM_mem hM hB htM hc
        obtain ⟨haSM, hmul⟩ := bMul_bSup_eq hB hM hbcB hSbc ZFSet.sep_subset
        rw [bvMemM_unfold (x := t) (y := b), hmul]
        refine bSup_le hB haSM ZFSet.sep_subset htcB fun m hm ↦ ?_
        obtain ⟨_, m', hm'S, rfl⟩ := ZFSet.mem_sep.mp hm
        obtain ⟨_, t', s', ht's', hs', rfl⟩ := ZFSet.mem_sep.mp hm'S
        have ht'M : t' ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hb ht's')
        have hbc_le_right : ZFSet.pair (bvEqM bSet leB bZero bOne b c)
            (bInf bSet leB bOne (bSet.sep fun w' ↦ ∃ t'' s'' : ZFSet.{u},
              ZFSet.pair t'' s'' ∈ b ∧ s'' ∈ bSet ∧
                w' = bHimp bSet leB bZero bOne s'' (bvMemM bSet leB bZero bOne t'' c))) ∈
            leB := by
          rw [bvEqM_unfold]
          have hS1 := sep_bvHalfEq_mem hM hB hb hc
          have hS2 := sep_bvHalfEq_mem hM hB hc hb
          exact bMul_le_left hB hM (bInf_mem hB hM hS1 ZFSet.sep_subset)
            (bInf_mem hB hM hS2 ZFSet.sep_subset)
        have hinf_le := bInf_le hB hM (sep_bvHalfEq_mem hM hB hb hc) ZFSet.sep_subset
          (ZFSet.mem_sep.mpr ⟨bHimp_mem hB hM hs' (bvMemM_mem_bSet hM hB ht'M hc),
            t', s', ht's', hs', rfl⟩)
        have hs'_le : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne b c) s')
            (bvMemM bSet leB bZero bOne t' c) ∈ leB := by
          rw [bMul_comm hB hM hbcB hs']
          exact (bMul_le_iff_le_bHimp hB hM hs' hbcB
            (bvMemM_mem_bSet hM hB ht'M hc)).mpr
            (bLe_trans hB hbcB
              (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hb hc) ZFSet.sep_subset)
              (bHimp_mem hB hM hs' (bvMemM_mem_bSet hM hB ht'M hc))
              hbc_le_right hinf_le)
        have hrearr : bMul bSet leB bOne (bvEqM bSet leB bZero bOne b c)
            (bMul bSet leB bOne (bvEqM bSet leB bZero bOne t t') s') =
            bMul bSet leB bOne (bvEqM bSet leB bZero bOne t t')
              (bMul bSet leB bOne (bvEqM bSet leB bZero bOne b c) s') := by
          rw [← bMul_assoc hB hM hbcB (bvEqM_mem_bSet hM hB htM ht'M) hs',
            bMul_comm hB hM hbcB (bvEqM_mem_bSet hM hB htM ht'M),
            bMul_assoc hB hM (bvEqM_mem_bSet hM hB htM ht'M) hbcB hs']
        rw [hrearr]
        refine bLe_trans hB
          (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM ht'M)
            (bMul_mem hB hM hbcB hs'))
          (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM ht'M)
            (bvMemM_mem_bSet hM hB ht'M hc)) htcB
          (bMul_le_bMul hB hM (bvEqM_mem_bSet hM hB htM ht'M)
            (bvEqM_mem_bSet hM hB htM ht'M)
            (bMul_mem hB hM hbcB hs') (bvMemM_mem_bSet hM hB ht'M hc)
            (bLe_refl hB (bvEqM_mem_bSet hM hB htM ht'M)) hs'_le) ?_
        have hSt'c := sep_bvMemM_mem hM hB ht'M hc
        obtain ⟨haSM', hmul'⟩ := bMul_bSup_eq hB hM (bvEqM_mem_bSet hM hB htM ht'M)
          hSt'c ZFSet.sep_subset
        rw [bvMemM_unfold (x := t') (y := c), hmul']
        refine bSup_le hB haSM' ZFSet.sep_subset htcB fun m'' hm'' ↦ ?_
        obtain ⟨_, k, hkS, rfl⟩ := ZFSet.mem_sep.mp hm''
        obtain ⟨_, r, q, hrq, hqB, rfl⟩ := ZFSet.mem_sep.mp hkS
        have hrM : r ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hc hrq)
        have hassoc' : bMul bSet leB bOne (bvEqM bSet leB bZero bOne t t')
            (bMul bSet leB bOne (bvEqM bSet leB bZero bOne t' r) q) =
            bMul bSet leB bOne (bMul bSet leB bOne (bvEqM bSet leB bZero bOne t t')
              (bvEqM bSet leB bZero bOne t' r)) q :=
          (bMul_assoc hB hM (bvEqM_mem_bSet hM hB htM ht'M)
            (bvEqM_mem_bSet hM hB ht'M hrM) hqB).symm
        rw [hassoc']
        refine bLe_trans hB
          (bMul_mem hB hM (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM ht'M)
            (bvEqM_mem_bSet hM hB ht'M hrM)) hqB)
          (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM hrM) hqB) htcB
          (bMul_le_bMul hB hM
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM ht'M) (bvEqM_mem_bSet hM hB ht'M hrM))
            (bvEqM_mem_bSet hM hB htM hrM) hqB hqB
            (hsub t s hts t' r htM ht'M hrM) (bLe_refl hB hqB)) ?_
        rw [bvMemM_unfold]
        exact le_bSup hB hStc ZFSet.sep_subset
          (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM hrM) hqB,
            r, q, hrq, hqB, rfl⟩)
      have hrearr12 : bMul bSet leB bOne s (bMul bSet leB bOne (bvEqM bSet leB bZero bOne a b)
          (bvEqM bSet leB bZero bOne b c)) =
          bMul bSet leB bOne (bvEqM bSet leB bZero bOne b c)
            (bMul bSet leB bOne (bvEqM bSet leB bZero bOne a b) s) := by
        rw [bMul_comm hB hM hs (bMul_mem hB hM habB hbcB),
          bMul_assoc hB hM habB hbcB hs,
          bMul_comm hB hM habB (bMul_mem hB hM hbcB hs),
          bMul_assoc hB hM hbcB hs habB,
          bMul_comm hB hM hs habB]
      rw [hrearr12]
      exact bLe_trans hB
        (bMul_mem hB hM hbcB (bMul_mem hB hM habB hs))
        (bMul_mem hB hM hbcB (bvMemM_mem_bSet hM hB htM hb)) htcB
        (bMul_le_bMul hB hM hbcB hbcB
          (bMul_mem hB hM habB hs) (bvMemM_mem_bSet hM hB htM hb)
          (bLe_refl hB hbcB) h1) h2
    intro x
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h x ih =>
      intro y z hx hy hz
      have hxyB := bvEqM_mem_bSet hM hB hx hy
      have hyzB := bvEqM_mem_bSet hM hB hy hz
      have hleft := half_trans x y z hx hy hz fun t s hts u v htM hu hv ↦
        ih t (ZFSet.rank_lt_of_pair_mem hts) u v htM hu hv
      have hright_zyx : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x y)
          (bvEqM bSet leB bZero bOne y z))
          (bInf bSet leB bOne (bSet.sep fun w ↦ ∃ r q : ZFSet.{u},
            ZFSet.pair r q ∈ z ∧ q ∈ bSet ∧
              w = bHimp bSet leB bZero bOne q (bvMemM bSet leB bZero bOne r x))) ∈ leB := by
        have hSM := sep_bvHalfEq_mem hM hB hz hx
        refine le_bInf hB hM hSM ZFSet.sep_subset (bMul_mem hB hM hxyB hyzB) fun w hw ↦ ?_
        obtain ⟨_, r, q, hrq, hq, rfl⟩ := ZFSet.mem_sep.mp hw
        have hrM : r ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hz hrq)
        have hrxB := bvMemM_mem_bSet hM hB hrM hx
        rw [← bMul_le_iff_le_bHimp hB hM hq (bMul_mem hB hM hxyB hyzB) hrxB]
        have h1 : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne z y) q)
            (bvMemM bSet leB bZero bOne r y) ∈ leB := by
          have hzy_le_left : ZFSet.pair (bvEqM bSet leB bZero bOne z y)
              (bInf bSet leB bOne (bSet.sep fun w' ↦ ∃ r' q' : ZFSet.{u},
                ZFSet.pair r' q' ∈ z ∧ q' ∈ bSet ∧
                  w' = bHimp bSet leB bZero bOne q' (bvMemM bSet leB bZero bOne r' y))) ∈ leB := by
            rw [bvEqM_unfold]
            exact bMul_le_left hB hM
              (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hz hy) ZFSet.sep_subset)
              (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hz) ZFSet.sep_subset)
          have hinf_le := bInf_le hB hM (sep_bvHalfEq_mem hM hB hz hy) ZFSet.sep_subset
            (ZFSet.mem_sep.mpr ⟨bHimp_mem hB hM hq (bvMemM_mem_bSet hM hB hrM hy),
              r, q, hrq, hq, rfl⟩)
          have hzy_himp := bLe_trans hB (bvEqM_mem_bSet hM hB hz hy)
            (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hz hy) ZFSet.sep_subset)
            (bHimp_mem hB hM hq (bvMemM_mem_bSet hM hB hrM hy)) hzy_le_left hinf_le
          rw [bMul_comm hB hM (bvEqM_mem_bSet hM hB hz hy) hq]
          exact (bMul_le_iff_le_bHimp hB hM hq (bvEqM_mem_bSet hM hB hz hy)
            (bvMemM_mem_bSet hM hB hrM hy)).mpr hzy_himp
        have h2 : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne y x)
            (bvMemM bSet leB bZero bOne r y)) (bvMemM bSet leB bZero bOne r x) ∈ leB := by
          have hSry := sep_bvMemM_mem hM hB hrM hy
          have hSrx := sep_bvMemM_mem hM hB hrM hx
          obtain ⟨haSM, hmul⟩ :=
            bMul_bSup_eq hB hM (bvEqM_mem_bSet hM hB hy hx) hSry ZFSet.sep_subset
          rw [bvMemM_unfold (x := r) (y := y), hmul]
          refine bSup_le hB haSM ZFSet.sep_subset hrxB fun m hm ↦ ?_
          obtain ⟨_, m', hm'S, rfl⟩ := ZFSet.mem_sep.mp hm
          obtain ⟨_, t', s', ht's', hs', rfl⟩ := ZFSet.mem_sep.mp hm'S
          have ht'M : t' ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hy ht's')
          have hyx_le_right : ZFSet.pair (bvEqM bSet leB bZero bOne y x)
              (bInf bSet leB bOne (bSet.sep fun w' ↦ ∃ t'' s'' : ZFSet.{u},
                ZFSet.pair t'' s'' ∈ y ∧ s'' ∈ bSet ∧
                  w' = bHimp bSet leB bZero bOne s'' (bvMemM bSet leB bZero bOne t'' x))) ∈
                leB := by
            rw [bvEqM_unfold]
            exact bMul_le_left hB hM
              (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hx) ZFSet.sep_subset)
              (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hx hy) ZFSet.sep_subset)
          have hinf_le := bInf_le hB hM (sep_bvHalfEq_mem hM hB hy hx) ZFSet.sep_subset
            (ZFSet.mem_sep.mpr ⟨bHimp_mem hB hM hs' (bvMemM_mem_bSet hM hB ht'M hx),
              t', s', ht's', hs', rfl⟩)
          have hs'_le : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne y x) s')
              (bvMemM bSet leB bZero bOne t' x) ∈ leB := by
            rw [bMul_comm hB hM (bvEqM_mem_bSet hM hB hy hx) hs']
            exact (bMul_le_iff_le_bHimp hB hM hs' (bvEqM_mem_bSet hM hB hy hx)
              (bvMemM_mem_bSet hM hB ht'M hx)).mpr
              (bLe_trans hB (bvEqM_mem_bSet hM hB hy hx)
                (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hx) ZFSet.sep_subset)
                (bHimp_mem hB hM hs' (bvMemM_mem_bSet hM hB ht'M hx)) hyx_le_right hinf_le)
          have hrearr : bMul bSet leB bOne (bvEqM bSet leB bZero bOne y x)
              (bMul bSet leB bOne (bvEqM bSet leB bZero bOne r t') s') =
              bMul bSet leB bOne (bvEqM bSet leB bZero bOne r t')
                (bMul bSet leB bOne (bvEqM bSet leB bZero bOne y x) s') := by
            rw [← bMul_assoc hB hM (bvEqM_mem_bSet hM hB hy hx)
                (bvEqM_mem_bSet hM hB hrM ht'M) hs',
              bMul_comm hB hM (bvEqM_mem_bSet hM hB hy hx) (bvEqM_mem_bSet hM hB hrM ht'M),
              bMul_assoc hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
                (bvEqM_mem_bSet hM hB hy hx) hs']
          rw [hrearr]
          refine bLe_trans hB
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
              (bMul_mem hB hM (bvEqM_mem_bSet hM hB hy hx) hs'))
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
              (bvMemM_mem_bSet hM hB ht'M hx)) hrxB
            (bMul_le_bMul hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
              (bvEqM_mem_bSet hM hB hrM ht'M)
              (bMul_mem hB hM (bvEqM_mem_bSet hM hB hy hx) hs')
              (bvMemM_mem_bSet hM hB ht'M hx)
              (bLe_refl hB (bvEqM_mem_bSet hM hB hrM ht'M)) hs'_le) ?_
          have hSt'x := sep_bvMemM_mem hM hB ht'M hx
          obtain ⟨haSM', hmul'⟩ := bMul_bSup_eq hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
            hSt'x ZFSet.sep_subset
          rw [bvMemM_unfold (x := t') (y := x), hmul']
          refine bSup_le hB haSM' ZFSet.sep_subset hrxB fun m'' hm'' ↦ ?_
          obtain ⟨_, k, hkS, rfl⟩ := ZFSet.mem_sep.mp hm''
          obtain ⟨_, t, s, hts, hsB, rfl⟩ := ZFSet.mem_sep.mp hkS
          have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hx hts)
          have hassoc' : bMul bSet leB bOne (bvEqM bSet leB bZero bOne r t')
              (bMul bSet leB bOne (bvEqM bSet leB bZero bOne t' t) s) =
              bMul bSet leB bOne (bMul bSet leB bOne (bvEqM bSet leB bZero bOne r t')
                (bvEqM bSet leB bZero bOne t' t)) s :=
            (bMul_assoc hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
              (bvEqM_mem_bSet hM hB ht'M htM) hsB).symm
          rw [hassoc']
          have hih : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne r t')
              (bvEqM bSet leB bZero bOne t' t)) (bvEqM bSet leB bZero bOne r t) ∈ leB := by
            have hih0 := ih t (ZFSet.rank_lt_of_pair_mem hts) t' r htM ht'M hrM
            rw [bvEqM_symm hM hB htM ht'M, bvEqM_symm hM hB ht'M hrM,
              bvEqM_symm hM hB htM hrM,
              bMul_comm hB hM (bvEqM_mem_bSet hM hB ht'M htM)
                (bvEqM_mem_bSet hM hB hrM ht'M)] at hih0
            exact hih0
          refine bLe_trans hB
            (bMul_mem hB hM (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
              (bvEqM_mem_bSet hM hB ht'M htM)) hsB)
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM htM) hsB) hrxB
            (bMul_le_bMul hB hM
              (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM ht'M)
                (bvEqM_mem_bSet hM hB ht'M htM))
              (bvEqM_mem_bSet hM hB hrM htM) hsB hsB hih (bLe_refl hB hsB)) ?_
          rw [bvMemM_unfold]
          exact le_bSup hB hSrx ZFSet.sep_subset
            (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB hrM htM) hsB,
              t, s, hts, hsB, rfl⟩)
        have hrearr12 : bMul bSet leB bOne q (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x y)
            (bvEqM bSet leB bZero bOne y z)) =
            bMul bSet leB bOne (bvEqM bSet leB bZero bOne y x)
              (bMul bSet leB bOne (bvEqM bSet leB bZero bOne z y) q) := by
          rw [bvEqM_symm hM hB hy hx, bvEqM_symm hM hB hz hy,
            ← bMul_assoc hB hM hq hxyB hyzB, bMul_comm hB hM hq hxyB,
            bMul_assoc hB hM hxyB hq hyzB, bMul_comm hB hM hq hyzB]
        rw [hrearr12]
        exact bLe_trans hB
          (bMul_mem hB hM (bvEqM_mem_bSet hM hB hy hx)
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB hz hy) hq))
          (bMul_mem hB hM (bvEqM_mem_bSet hM hB hy hx)
            (bvMemM_mem_bSet hM hB hrM hy)) hrxB
          (bMul_le_bMul hB hM (bvEqM_mem_bSet hM hB hy hx) (bvEqM_mem_bSet hM hB hy hx)
            (bMul_mem hB hM (bvEqM_mem_bSet hM hB hz hy) hq)
            (bvMemM_mem_bSet hM hB hrM hy)
            (bLe_refl hB (bvEqM_mem_bSet hM hB hy hx)) h1) h2
      rw [bvEqM_unfold (x := x) (y := z)]
      exact le_bMul hB hM
        (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hx hz) ZFSet.sep_subset)
        (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hz hx) ZFSet.sep_subset)
        (bMul_mem hB hM hxyB hyzB) hleft hright_zyx
  exact ⟨htrans, fun x x' y hx hx' hy ↦ bMul_bvEqM_le_bvMemM_left hM hB htrans hx hx' hy⟩

/-- Internal transitivity axiom for `bvEqM` (`Def Booleanvaluedmodeldef` (3)). -/
theorem bvEqM_trans {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y z : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x y)
      (bvEqM bSet leB bZero bOne y z)) (bvEqM bSet leB bZero bOne x z) ∈ leB :=
  (bvEqM_trans_and_congr hM hB).1 x y z hx hy hz

/-- Left congruence of `bvMemM` with respect to `bvEqM`. -/
theorem bvMemM_congr_left {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x x' y : ZFSet.{u}} (hx : x ∈ M) (hx' : x' ∈ M) (hy : y ∈ M) :
    ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x x')
      (bvMemM bSet leB bZero bOne x' y)) (bvMemM bSet leB bZero bOne x y) ∈ leB :=
  (bvEqM_trans_and_congr hM hB).2 x x' y hx hx' hy

/-- Right congruence of `bvMemM` with respect to `bvEqM`. -/
theorem bvMemM_congr_right {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y y' : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hy' : y' ∈ M) :
    ZFSet.pair (bMul bSet leB bOne (bvMemM bSet leB bZero bOne x y)
      (bvEqM bSet leB bZero bOne y y')) (bvMemM bSet leB bZero bOne x y') ∈ leB := by
  let htr := hM.isTransitiveClass
  have hyy'B := bvEqM_mem_bSet hM hB hy hy'
  have hSM := sep_bvMemM_mem hM hB hx hy
  obtain ⟨haSM, hmul⟩ := bMul_bSup_eq hB hM hyy'B hSM ZFSet.sep_subset
  rw [bMul_comm hB hM (bvMemM_mem_bSet hM hB hx hy) hyy'B, bvMemM_unfold (x := x) (y := y), hmul]
  refine bSup_le hB haSM ZFSet.sep_subset (bvMemM_mem_bSet hM hB hx hy') fun m hm ↦ ?_
  obtain ⟨_, b', hb'S, rfl⟩ := ZFSet.mem_sep.mp hm
  obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb'S
  have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hy hts)
  have hty'B := bvMemM_mem_bSet hM hB htM hy'
  have hxy'B := bvMemM_mem_bSet hM hB hx hy'
  have hy_le_left : ZFSet.pair (bvEqM bSet leB bZero bOne y y')
      (bInf bSet leB bOne (bSet.sep fun w' ↦ ∃ t' s' : ZFSet.{u},
        ZFSet.pair t' s' ∈ y ∧ s' ∈ bSet ∧
          w' = bHimp bSet leB bZero bOne s' (bvMemM bSet leB bZero bOne t' y'))) ∈ leB := by
    rw [bvEqM_unfold]
    exact bMul_le_left hB hM (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hy') ZFSet.sep_subset)
      (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy' hy) ZFSet.sep_subset)
  have hinf_le := bInf_le hB hM (sep_bvHalfEq_mem hM hB hy hy') ZFSet.sep_subset
    (ZFSet.mem_sep.mpr ⟨bHimp_mem hB hM hs hty'B, t, s, hts, hs, rfl⟩)
  have hys_le : ZFSet.pair (bMul bSet leB bOne (bvEqM bSet leB bZero bOne y y') s)
      (bvMemM bSet leB bZero bOne t y') ∈ leB := by
    rw [bMul_comm hB hM hyy'B hs]
    exact (bMul_le_iff_le_bHimp hB hM hs hyy'B hty'B).mpr
      (bLe_trans hB hyy'B
        (bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hy') ZFSet.sep_subset)
        (bHimp_mem hB hM hs hty'B) hy_le_left hinf_le)
  have hrearr : bMul bSet leB bOne (bvEqM bSet leB bZero bOne y y')
      (bMul bSet leB bOne (bvEqM bSet leB bZero bOne x t) s) =
      bMul bSet leB bOne (bvEqM bSet leB bZero bOne x t)
        (bMul bSet leB bOne (bvEqM bSet leB bZero bOne y y') s) := by
    rw [← bMul_assoc hB hM hyy'B (bvEqM_mem_bSet hM hB hx htM) hs,
      bMul_comm hB hM hyy'B (bvEqM_mem_bSet hM hB hx htM),
      bMul_assoc hB hM (bvEqM_mem_bSet hM hB hx htM) hyy'B hs]
  rw [hrearr]
  refine bLe_trans hB
    (bMul_mem hB hM (bvEqM_mem_bSet hM hB hx htM) (bMul_mem hB hM hyy'B hs))
    (bMul_mem hB hM (bvEqM_mem_bSet hM hB hx htM) hty'B) hxy'B
    (bMul_le_bMul hB hM (bvEqM_mem_bSet hM hB hx htM) (bvEqM_mem_bSet hM hB hx htM)
      (bMul_mem hB hM hyy'B hs) hty'B
      (bLe_refl hB (bvEqM_mem_bSet hM hB hx htM)) hys_le)
    (bvMemM_congr_left hM hB hx htM hy')

/-- **Def `Booleanvaluedmodeldef` (4)** (`bvMemM_congr`): full Boolean congruence of `bvMemM` in
both arguments inside `M`. -/
theorem bvMemM_congr {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y v w : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hv : v ∈ M) (hw : w ∈ M) :
    ZFSet.pair (bMul bSet leB bOne (bMul bSet leB bOne (bvMemM bSet leB bZero bOne x y)
      (bvEqM bSet leB bZero bOne v x)) (bvEqM bSet leB bZero bOne w y))
      (bvMemM bSet leB bZero bOne v w) ∈ leB := by
  have h1 : ZFSet.pair (bMul bSet leB bOne (bvMemM bSet leB bZero bOne x y)
      (bvEqM bSet leB bZero bOne v x)) (bvMemM bSet leB bZero bOne v y) ∈ leB := by
    rw [bMul_comm hB hM (bvMemM_mem_bSet hM hB hx hy) (bvEqM_mem_bSet hM hB hv hx)]
    exact bvMemM_congr_left hM hB hv hx hy
  have h2 : ZFSet.pair (bMul bSet leB bOne (bMul bSet leB bOne (bvMemM bSet leB bZero bOne x y)
      (bvEqM bSet leB bZero bOne v x)) (bvEqM bSet leB bZero bOne w y))
      (bMul bSet leB bOne (bvMemM bSet leB bZero bOne v y)
        (bvEqM bSet leB bZero bOne y w)) ∈ leB := by
    rw [bvEqM_symm hM hB hw hy]
    exact bMul_le_bMul hB hM
      (bMul_mem hB hM (bvMemM_mem_bSet hM hB hx hy) (bvEqM_mem_bSet hM hB hv hx))
      (bvMemM_mem_bSet hM hB hv hy)
      (bvEqM_mem_bSet hM hB hy hw) (bvEqM_mem_bSet hM hB hy hw)
      h1 (bLe_refl hB (bvEqM_mem_bSet hM hB hy hw))
  exact bLe_trans hB
    (bMul_mem hB hM (bMul_mem hB hM (bvMemM_mem_bSet hM hB hx hy)
      (bvEqM_mem_bSet hM hB hv hx)) (bvEqM_mem_bSet hM hB hw hy))
    (bMul_mem hB hM (bvMemM_mem_bSet hM hB hv hy) (bvEqM_mem_bSet hM hB hy hw))
    (bvMemM_mem_bSet hM hB hv hw) h2 (bvMemM_congr_right hM hB hv hy hw)

/-- Internal Boolean equality `bvEqM x y` agrees with the bi-implication infimum over `dom(x) ∪
dom(y)`: `⋀_{t ∈ dom(x) ∪ dom(y)} (‖t ∈ x‖_B ⇔ ‖t ∈ y‖_B)` for all `x, y ∈ M`. -/
theorem bvEqM_eq_bInf_bBihimp {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    let S := bSet.sep fun b ↦ ∃ t ∈ nameDom x ∪ nameDom y,
      b = bBihimp bSet leB bZero bOne (bvMemM bSet leB bZero bOne t x)
        (bvMemM bSet leB bZero bOne t y)
    S ∈ M ∧ bvEqM bSet leB bZero bOne x y = bInf bSet leB bOne S := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hleM := hB.2.1
  have hb0M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M := htr.mem_of_mem hbM hB.2.2.2.1
  have hdMem := isDef_bvMemM hM hB
  have hdHimp := isDef_isBHimp hM hbM hleM hb0M hb1M
  have hdMul := isDef_isBMul hM hbM hleM
  let D := nameDom x ∪ nameDom y
  have hDM : D ∈ M := by
    have hD1 : nameDom x ∈ M :=
      (IsDef.ex (isDef_pairMem_const hM ⟨x, hx⟩ 1 0)).congr (fun _ ↦
        ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hx hp)⟩, hp⟩,
          fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩⟩) |>.sep_mem htr hM.satisfiesComprehension
        (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hx))
    have hD2 : nameDom y ∈ M :=
      (IsDef.ex (isDef_pairMem_const hM ⟨y, hy⟩ 1 0)).congr (fun _ ↦
        ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hy hp)⟩, hp⟩,
          fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩⟩) |>.sep_mem htr hM.satisfiesComprehension
        (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hy))
    exact hM.isRudimentaryClosed.union_mem hD1 hD2
  let S := bSet.sep fun b ↦ ∃ t ∈ D,
    b = bBihimp bSet leB bZero bOne (bvMemM bSet leB bZero bOne t x)
      (bvMemM bSet leB bZero bOne t y)
  have hSM : S ∈ M := by
    let hdBih : IsDef M 3 fun xs ↦
        (xs 0).1 ∈ bSet ∧ (xs 1).1 ∈ bSet ∧
          (xs 2).1 = bBihimp bSet leB bZero bOne (xs 0).1 (xs 1).1 :=
      IsDef.congr (fun xs ↦ by
        simp only [bBihimp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
        have h12 := bHimp_mem hB hM h0 h1
        have h21 := bHimp_mem hB hM h1 h0
        constructor
        · intro heq0
          exact ⟨⟨_, htr.mem_of_mem hbM h12⟩, ⟨_, htr.mem_of_mem hbM h21⟩,
            (isBHimp_iff hB hM h0 h1).mpr rfl, (isBHimp_iff hB hM h1 h0).mpr rfl,
            (isBMul_iff hB hM h12 h21).mpr heq0⟩
        · rintro ⟨a, b, ha, hb, hm⟩
          have ha' := (isBHimp_iff hB hM h0 h1).mp ha
          have hb' := (isBHimp_iff hB hM h1 h0).mp hb
          rw [ha', hb'] at hm
          exact (isBMul_iff hB hM h12 h21).mp hm) <|
        (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
        (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
        IsDef.ex (IsDef.ex ((hdHimp.relabel ![2, 3, 1]).and
          ((hdHimp.relabel ![3, 2, 0]).and (hdMul.relabel ![1, 0, 4]))))
    refine (IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨t, htD, heq0⟩
        have htM := htr.mem_of_mem hDM htD
        have htxB := bvMemM_mem_bSet hM hB htM hx
        have htyB := bvMemM_mem_bSet hM hB htM hy
        exact ⟨⟨t, htM⟩, htD, ⟨_, htr.mem_of_mem hbM htxB⟩, ⟨_, htr.mem_of_mem hbM htyB⟩,
          rfl, rfl, htxB, htyB, heq0⟩
      · rintro ⟨t, htD, a, b, ha, hb, _, _, heq⟩
        rw [ha, hb] at heq
        exact ⟨t.1, htD, heq⟩) <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨D, hDM⟩).and <|
        IsDef.ex (IsDef.ex ((((hdMem.relabel ![1, 0, 2]).fix ⟨x, hx⟩).relabel ![2, 1]).and
          ((((hdMem.relabel ![1, 0, 2]).fix ⟨y, hy⟩).relabel ![2, 0]).and
            (hdBih.relabel ![1, 0, 3])))))).sep_mem htr hM.satisfiesComprehension hbM
  refine ⟨hSM, bLe_antisymm hB (bvEqM_mem_bSet hM hB hx hy) (bInf_mem hB hM hSM ZFSet.sep_subset)
    (le_bInf hB hM hSM ZFSet.sep_subset (bvEqM_mem_bSet hM hB hx hy) fun b hb ↦ ?_) ?_⟩
  · obtain ⟨_, t, htD, rfl⟩ := ZFSet.mem_sep.mp hb
    have htM := htr.mem_of_mem hDM htD
    have htxB := bvMemM_mem_bSet hM hB htM hx
    have htyB := bvMemM_mem_bSet hM hB htM hy
    have hxyB := bvEqM_mem_bSet hM hB hx hy
    refine le_bMul hB hM (bHimp_mem hB hM htxB htyB) (bHimp_mem hB hM htyB htxB) hxyB ?_ ?_
    · rw [← bMul_le_iff_le_bHimp hB hM htxB hxyB htyB]
      have hcr := bvMemM_congr_right hM hB htM hx hy
      simpa only [bMul_comm hB hM htxB hxyB] using hcr
    · rw [← bMul_le_iff_le_bHimp hB hM htyB hxyB htxB]
      have hcr := bvMemM_congr_right hM hB htM hy hx
      simpa only [bMul_comm hB hM htyB hxyB, bvEqM_symm hM hB hx hy] using hcr
  · rw [bvEqM_unfold]
    have hxB := bInf_mem hB hM (sep_bvHalfEq_mem hM hB hx hy) ZFSet.sep_subset
    have hyB := bInf_mem hB hM (sep_bvHalfEq_mem hM hB hy hx) ZFSet.sep_subset
    have hinfB := bInf_mem hB hM hSM ZFSet.sep_subset
    refine le_bMul hB hM hxB hyB hinfB
      (le_bInf hB hM (sep_bvHalfEq_mem hM hB hx hy) ZFSet.sep_subset hinfB fun b hb ↦ ?_)
      (le_bInf hB hM (sep_bvHalfEq_mem hM hB hy hx) ZFSet.sep_subset hinfB fun b hb ↦ ?_)
    · obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hx hts)
      have htxB := bvMemM_mem_bSet hM hB htM hx
      have htyB := bvMemM_mem_bSet hM hB htM hy
      have htD : t ∈ D := ZFSet.mem_union.mpr (.inl (mem_nameDom_iff.mpr ⟨s, hts⟩))
      have hts_le : ZFSet.pair s (bvMemM bSet leB bZero bOne t x) ∈ leB := by
        rw [bvMemM_unfold]
        exact bLe_trans hB hs (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs)
          (bSup_mem hB (sep_bvMemM_mem hM hB htM hx) ZFSet.sep_subset)
          (by rw [bvEqM_refl hM hB t htM, bOne_bMul hB hM hs]; exact bLe_refl hB hs)
          (le_bSup hB (sep_bvMemM_mem hM hB htM hx) ZFSet.sep_subset
            (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs,
              t, s, hts, hs, rfl⟩))
      have hinf_le := bInf_le hB hM hSM ZFSet.sep_subset (ZFSet.mem_sep.mpr
        ⟨bBihimp_mem hB hM htxB htyB, t, htD, rfl⟩)
      have hxy_le := bLe_trans hB hinfB (bBihimp_mem hB hM htxB htyB)
        (bHimp_mem hB hM htxB htyB) hinf_le
        (bMul_le_left hB hM (bHimp_mem hB hM htxB htyB) (bHimp_mem hB hM htyB htxB))
      exact bLe_trans hB hinfB (bHimp_mem hB hM htxB htyB) (bHimp_mem hB hM hs htyB) hxy_le
        (le_bHimp_of_le hB hM htxB hs htyB htyB hts_le (bLe_refl hB htyB))
    · obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hy hts)
      have htxB := bvMemM_mem_bSet hM hB htM hx
      have htyB := bvMemM_mem_bSet hM hB htM hy
      have htD : t ∈ D := ZFSet.mem_union.mpr (.inr (mem_nameDom_iff.mpr ⟨s, hts⟩))
      have hts_le : ZFSet.pair s (bvMemM bSet leB bZero bOne t y) ∈ leB := by
        rw [bvMemM_unfold]
        exact bLe_trans hB hs (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs)
          (bSup_mem hB (sep_bvMemM_mem hM hB htM hy) ZFSet.sep_subset)
          (by rw [bvEqM_refl hM hB t htM, bOne_bMul hB hM hs]; exact bLe_refl hB hs)
          (le_bSup hB (sep_bvMemM_mem hM hB htM hy) ZFSet.sep_subset
            (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hs,
              t, s, hts, hs, rfl⟩))
      have hinf_le := bInf_le hB hM hSM ZFSet.sep_subset (ZFSet.mem_sep.mpr
        ⟨bBihimp_mem hB hM htxB htyB, t, htD, rfl⟩)
      have hyx_le := bLe_trans hB hinfB (bBihimp_mem hB hM htxB htyB)
        (bHimp_mem hB hM htyB htxB) hinf_le
        (bMul_le_right hB hM (bHimp_mem hB hM htxB htyB) (bHimp_mem hB hM htyB htxB))
      exact bLe_trans hB hinfB (bHimp_mem hB hM htyB htxB) (bHimp_mem hB hM hs htxB) hyx_le
        (le_bHimp_of_le hB hM htyB hs htxB htxB hts_le (bLe_refl hB htxB))

private lemma sep_retractName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {τ σ : ZFSet.{u}} (hτM : τ ∈ M) (hσM : σ ∈ M) :
    (bPoset bSet bZero).sep (fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
      retractName bSet leB bZero z = retractName bSet leB bZero σ) ∈ M := by
  let htr := hM.isTransitiveClass
  have hbpM := (hB.bPoset_mem hM).1
  obtain ⟨hretMem, hretDef⟩ := IsZFModel.retractName_mem_and_def hM hB
  have hrσM : retractName bSet leB bZero σ ∈ M := hretMem σ hσM
  have hdZp : IsDef M 2 fun xs ↦ ZFSet.pair (xs 0).1 (xs 1).1 ∈ τ :=
    ((zfDef_pairMem.toIsDef hM).relabel ![1, 2, 0]).fix ⟨τ, hτM⟩
  have hdRet : IsDef M 1 fun xs ↦
      retractName bSet leB bZero (xs 0).1 = retractName bSet leB bZero σ :=
    ((hretDef.relabel ![1, 0]).fix ⟨retractName bSet leB bZero σ, hrσM⟩).congr fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  exact ((IsDef.ex (hdZp.and (hdRet.relabel ![0]))).congr fun _ ↦
    ⟨fun ⟨z, hzp, heq⟩ ↦ ⟨⟨z, pair_left_mem_of_isTransitive htr
        (htr.mem_of_mem hτM hzp)⟩, hzp, heq⟩,
     fun ⟨z, hzp, heq⟩ ↦ ⟨z.1, hzp, heq⟩⟩).sep_mem htr hM.satisfiesComprehension hbpM

/-- For every `(bSet \ {bZero})`-name `x ∈ M`, `‖x = retractName x‖_B = bOne`. -/
theorem bvEqM_retractName_eq_bOne {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ x ∈ M, IsPName (bPoset bSet bZero) x →
      bvEqM bSet leB bZero bOne x (retractName bSet leB bZero x) = bOne := by
  let htr := hM.isTransitiveClass
  obtain ⟨hretMem, _⟩ := IsZFModel.retractName_mem_and_def hM hB
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hxM hxP
    have hrxM : retractName bSet leB bZero x ∈ M := hretMem x hxM
    have hx' := isPName_iff.mp hxP
    rw [bvEqM_unfold]
    have half1 : bInf bSet leB bOne (bSet.sep fun b ↦ ∃ t s : ZFSet.{u},
        ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
          b = bHimp bSet leB bZero bOne s
            (bvMemM bSet leB bZero bOne t (retractName bSet leB bZero x))) = bOne := by
      have hSM := sep_bvHalfEq_mem hM hB hxM hrxM
      refine bLe_antisymm hB (bInf_mem hB hM hSM ZFSet.sep_subset) hB.2.2.2.1
        (le_bOne hB (bInf_mem hB hM hSM ZFSet.sep_subset))
        (le_bInf hB hM hSM ZFSet.sep_subset hB.2.2.2.1 fun b hb ↦ ?_)
      obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨_, _, heq, hsB, htP⟩ := hx' (ZFSet.pair t s) hts
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hts)
      have hrtM : retractName bSet leB bZero t ∈ M := hretMem t htM
      have hmemB := bvMemM_mem_bSet hM hB htM hrxM
      rw [← bMul_le_iff_le_bHimp hB hM hs hB.2.2.2.1 hmemB, bMul_bOne hB hM hs]
      let S := (bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ x ∧
        retractName bSet leB bZero z = retractName bSet leB bZero t
      have hS_mem : S ∈ M := sep_retractName_mem hM hB hxM htM
      have hS_sub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
      have hS_b : bSup bSet leB bZero S ∈ bSet := bSup_mem hB hS_mem hS_sub
      have hrmem : ZFSet.pair (retractName bSet leB bZero t) (bSup bSet leB bZero S) ∈
          retractName bSet leB bZero x :=
        mem_retractName_iff.mpr ⟨t, s, hsB, hts, rfl⟩
      have hs_le : ZFSet.pair s (bSup bSet leB bZero S) ∈ leB :=
        le_bSup hB hS_mem hS_sub (ZFSet.mem_sep.mpr ⟨hsB, t, hts, rfl⟩)
      have hmemSM := sep_bvMemM_mem hM hB htM hrxM
      rw [bvMemM_unfold]
      refine bLe_trans hB hs (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM hrtM) hS_b)
        (bSup_mem hB hmemSM ZFSet.sep_subset) ?_
        (le_bSup hB hmemSM ZFSet.sep_subset (ZFSet.mem_sep.mpr
          ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM hrtM) hS_b,
            retractName bSet leB bZero t, bSup bSet leB bZero S, hrmem, hS_b, rfl⟩))
      rw [ih t (ZFSet.rank_lt_of_pair_mem hts) htM htP, bOne_bMul hB hM hS_b]
      exact hs_le
    have half2 : bInf bSet leB bOne (bSet.sep fun b ↦ ∃ t s : ZFSet.{u},
        ZFSet.pair t s ∈ retractName bSet leB bZero x ∧ s ∈ bSet ∧
          b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t x)) = bOne := by
      have hSM := sep_bvHalfEq_mem hM hB hrxM hxM
      refine bLe_antisymm hB (bInf_mem hB hM hSM ZFSet.sep_subset) hB.2.2.2.1
        (le_bOne hB (bInf_mem hB hM hSM ZFSet.sep_subset))
        (le_bInf hB hM hSM ZFSet.sep_subset hB.2.2.2.1 fun b hb ↦ ?_)
      obtain ⟨_, t', s', ht's', hs', rfl⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨σ, p₀, hp₀, hσp₀, heq⟩ := mem_retractName_iff.mp ht's'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hσM : σ ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hσp₀)
      have hrσM : retractName bSet leB bZero σ ∈ M := hretMem σ hσM
      have hmemB := bvMemM_mem_bSet hM hB hrσM hxM
      rw [← bMul_le_iff_le_bHimp hB hM hs' hB.2.2.2.1 hmemB, bMul_bOne hB hM hs']
      let S := (bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ x ∧
        retractName bSet leB bZero z = retractName bSet leB bZero σ
      have hS_mem : S ∈ M := sep_retractName_mem hM hB hxM hσM
      have hS_sub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
      have hmemSM := sep_bvMemM_mem hM hB hrσM hxM
      rw [bvMemM_unfold]
      refine bSup_le hB hS_mem hS_sub (bSup_mem hB hmemSM ZFSet.sep_subset) fun p hpS ↦ ?_
      obtain ⟨hpB, z, hzp, hzEq⟩ := ZFSet.mem_sep.mp hpS
      obtain ⟨_, _, heq', _, hzP⟩ := hx' (ZFSet.pair z p) hzp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq'
      have hzM : z ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hzp)
      have hmemSM := sep_bvMemM_mem hM hB hrσM hxM
      have hrz_eq : bvEqM bSet leB bZero bOne (retractName bSet leB bZero σ) z = bOne := by
        rw [← hzEq, bvEqM_symm hM hB (hretMem z hzM) hzM]
        exact ih z (ZFSet.rank_lt_of_pair_mem hzp) hzM hzP
      refine bLe_trans hB (mem_bPoset_iff.mp hpB).1
        (bMul_mem hB hM (bvEqM_mem_bSet hM hB hrσM hzM) (mem_bPoset_iff.mp hpB).1)
        (bSup_mem hB hmemSM ZFSet.sep_subset) ?_
        (le_bSup hB hmemSM ZFSet.sep_subset (ZFSet.mem_sep.mpr
          ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB hrσM hzM) (mem_bPoset_iff.mp hpB).1,
            z, p, hzp, (mem_bPoset_iff.mp hpB).1, rfl⟩))
      rw [hrz_eq, bOne_bMul hB hM (mem_bPoset_iff.mp hpB).1]
      exact bLe_refl hB (mem_bPoset_iff.mp hpB).1
    rw [half1, half2, bMul_bOne hB hM hB.2.2.2.1]

/-- Internal Boolean truth value `‖φ(x⃗)‖_B ∈ bSet` quantifying over functional `B`-names
`M^B_fun` (`Def Booleanvaluedmodeldef`, L243–255). -/
noncomputable def bvEvalM (M : ZFClass.{u}) (bSet leB bZero bOne : ZFSet.{u}) :
    ∀ {n : ℕ}, SetFormula n → (Fin n → M) → ZFSet.{u}
  | _, .falsum, _ => bZero
  | _, .equal i j, x => bvEqM bSet leB bZero bOne (x i).1 (x j).1
  | _, .mem i j, x => bvMemM bSet leB bZero bOne (x i).1 (x j).1
  | _, .not φ, x => bNeg bSet leB bZero bOne (bvEvalM M bSet leB bZero bOne φ x)
  | _, .and φ ψ, x =>
      bMul bSet leB bOne (bvEvalM M bSet leB bZero bOne φ x) (bvEvalM M bSet leB bZero bOne ψ x)
  | _, .or φ ψ, x =>
      bAdd bSet leB bZero (bvEvalM M bSet leB bZero bOne φ x) (bvEvalM M bSet leB bZero bOne ψ x)
  | _, .imp φ ψ, x =>
      bAdd bSet leB bZero (bNeg bSet leB bZero bOne (bvEvalM M bSet leB bZero bOne φ x))
        (bvEvalM M bSet leB bZero bOne ψ x)
  | _, .iff φ ψ, x =>
      bMul bSet leB bOne
        (bAdd bSet leB bZero (bNeg bSet leB bZero bOne (bvEvalM M bSet leB bZero bOne φ x))
          (bvEvalM M bSet leB bZero bOne ψ x))
        (bAdd bSet leB bZero (bNeg bSet leB bZero bOne (bvEvalM M bSet leB bZero bOne ψ x))
          (bvEvalM M bSet leB bZero bOne φ x))
  | _, .all φ, x =>
      bInf bSet leB bOne (bSet.sep fun b ↦
        ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
          b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a))
  | _, .ex φ, x =>
      bSup bSet leB bZero (bSet.sep fun b ↦
        ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
          b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a))

/-- `bvEvalM` stays in `bSet`, respects `bvEqM`-congruence, and is uniformly first-order
definable inside `M`. -/
theorem bvEvalM_props {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ {n : ℕ} (φ : SetFormula n),
      (∀ x : Fin n → M, bvEvalM M bSet leB bZero bOne φ x ∈ bSet) ∧
      (∀ x y : Fin n → M, (∀ i, bvEqM bSet leB bZero bOne (x i).1 (y i).1 = bOne) →
        bvEvalM M bSet leB bZero bOne φ x = bvEvalM M bSet leB bZero bOne φ y) ∧
      IsDef M (n + 1) (fun xs ↦
        (xs 0).1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ)) := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hleM := hB.2.1
  have hb0M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M := htr.mem_of_mem hbM hB.2.2.2.1
  have hbpM := (hB.bPoset_mem hM).1
  have hdFN := isDef_isFunctionalName hM hbpM
  have hdEq := isDef_bvEqM hM hB
  have hdMem := isDef_bvMemM hM hB
  have hdMul := isDef_isBMul hM hbM hleM
  have hdAdd := isDef_isBAdd hM hbM hleM
  have hdNeg := isDef_isBNeg hM hbM hleM hb0M hb1M
  intro n φ
  induction φ with
  | falsum =>
    refine ⟨fun _ ↦ hB.2.2.1, fun _ _ _ ↦ rfl, ?_⟩
    exact (IsDef.of_const_eq 0 ⟨bZero, hb0M⟩).congr fun _ ↦ Iff.rfl
  | equal i j =>
    refine ⟨fun x ↦ bvEqM_mem_bSet hM hB (x i).2 (x j).2, fun x y hxy ↦ ?_, ?_⟩
    · refine bLe_antisymm hB (bvEqM_mem_bSet hM hB (x i).2 (x j).2)
        (bvEqM_mem_bSet hM hB (y i).2 (y j).2) ?_ ?_
      · have h1 := bvEqM_trans hM hB (y i).2 (x i).2 (x j).2
        rw [bvEqM_symm hM hB (y i).2 (x i).2, hxy i, bOne_bMul hB hM
          (bvEqM_mem_bSet hM hB (x i).2 (x j).2)] at h1
        have h2 := bvEqM_trans hM hB (y i).2 (x j).2 (y j).2
        rw [hxy j, bMul_bOne hB hM (bvEqM_mem_bSet hM hB (y i).2 (x j).2)] at h2
        exact bLe_trans hB (bvEqM_mem_bSet hM hB (x i).2 (x j).2)
          (bvEqM_mem_bSet hM hB (y i).2 (x j).2)
          (bvEqM_mem_bSet hM hB (y i).2 (y j).2) h1 h2
      · have h1 := bvEqM_trans hM hB (x i).2 (y i).2 (y j).2
        rw [hxy i, bOne_bMul hB hM (bvEqM_mem_bSet hM hB (y i).2 (y j).2)] at h1
        have h2 := bvEqM_trans hM hB (x i).2 (y j).2 (x j).2
        rw [bvEqM_symm hM hB (y j).2 (x j).2, hxy j,
          bMul_bOne hB hM (bvEqM_mem_bSet hM hB (x i).2 (y j).2)] at h2
        exact bLe_trans hB (bvEqM_mem_bSet hM hB (y i).2 (y j).2)
          (bvEqM_mem_bSet hM hB (x i).2 (y j).2)
          (bvEqM_mem_bSet hM hB (x i).2 (x j).2) h1 h2
    · exact (hdEq.relabel ![i.succ, j.succ, 0]).congr fun _ ↦ Iff.rfl
  | mem i j =>
    refine ⟨fun x ↦ bvMemM_mem_bSet hM hB (x i).2 (x j).2, fun x y hxy ↦ ?_, ?_⟩
    · refine bLe_antisymm hB (bvMemM_mem_bSet hM hB (x i).2 (x j).2)
        (bvMemM_mem_bSet hM hB (y i).2 (y j).2) ?_ ?_
      · have h := bvMemM_congr hM hB (x i).2 (x j).2 (y i).2 (y j).2
        rwa [bvEqM_symm hM hB (y i).2 (x i).2, bvEqM_symm hM hB (y j).2 (x j).2,
          hxy i, hxy j, bMul_bOne hB hM (bvMemM_mem_bSet hM hB (x i).2 (x j).2),
          bMul_bOne hB hM (bvMemM_mem_bSet hM hB (x i).2 (x j).2)] at h
      · have h := bvMemM_congr hM hB (y i).2 (y j).2 (x i).2 (x j).2
        rwa [hxy i, hxy j, bMul_bOne hB hM (bvMemM_mem_bSet hM hB (y i).2 (y j).2),
          bMul_bOne hB hM (bvMemM_mem_bSet hM hB (y i).2 (y j).2)] at h
    · exact (hdMem.relabel ![i.succ, j.succ, 0]).congr fun _ ↦ Iff.rfl
  | not φ ih =>
    obtain ⟨hmem, hcong, hdef⟩ := ih
    have hrel1 : ∀ {m : ℕ} (a : M) (xs : Fin (m + 1) → M),
        ((Matrix.vecCons a xs ∘ Fin.cases 0 (fun i ↦ i.succ.succ)) ∘ Fin.succ) =
          xs ∘ Fin.succ := fun a xs ↦ funext fun j ↦ by simp
    refine ⟨fun x ↦ bNeg_mem hB (hmem x), fun x y hxy ↦ by simp [bvEvalM, hcong x y hxy], ?_⟩
    refine IsDef.congr (fun xs ↦ by
      simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h0
        have haB := hmem (xs ∘ Fin.succ)
        exact ⟨⟨_, htr.mem_of_mem hbM haB⟩,
          congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel1 _ xs).symm,
          (isBNeg_iff hB hM haB).mpr h0⟩
      · rintro ⟨a, ha, hn⟩
        have ha' : a.1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ) :=
          ha.trans (congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel1 a xs))
        exact ((isBNeg_iff hB hM (ha' ▸ hmem (xs ∘ Fin.succ))).mp hn).trans
          (congrArg _ ha')) <|
      IsDef.ex ((hdef.relabel (Fin.cases 0 (fun i ↦ i.succ.succ))).and (hdNeg.relabel ![0, 1]))
  | and φ ψ ihφ ihψ =>
    obtain ⟨hmem1, hcong1, hdef1⟩ := ihφ
    obtain ⟨hmem2, hcong2, hdef2⟩ := ihψ
    have hrel2 : ∀ {m : ℕ} (a b : M) (xs : Fin (m + 1) → M) (k : Fin (m + 3)),
        ((Matrix.vecCons b (Matrix.vecCons a xs) ∘ Fin.cases k (fun i ↦ i.succ.succ.succ)) ∘
          Fin.succ) = xs ∘ Fin.succ := fun a b xs k ↦ funext fun j ↦ by simp
    refine ⟨fun x ↦ bMul_mem hB hM (hmem1 x) (hmem2 x),
      fun x y hxy ↦ by simp [bvEvalM, hcong1 x y hxy, hcong2 x y hxy], ?_⟩
    refine IsDef.congr (fun xs ↦ by
      simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h0
        have h1B := hmem1 (xs ∘ Fin.succ)
        have h2B := hmem2 (xs ∘ Fin.succ)
        exact ⟨⟨_, htr.mem_of_mem hbM h1B⟩, ⟨_, htr.mem_of_mem hbM h2B⟩,
          congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 _ _ xs 1).symm,
          congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 _ _ xs 0).symm,
          (isBMul_iff hB hM h1B h2B).mpr h0⟩
      · rintro ⟨a, b, ha, hb, hm⟩
        have ha' : a.1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ) :=
          ha.trans (congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 a b xs 1))
        have hb' : b.1 = bvEvalM M bSet leB bZero bOne ψ (xs ∘ Fin.succ) :=
          hb.trans (congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 a b xs 0))
        exact ((isBMul_iff hB hM (ha' ▸ hmem1 (xs ∘ Fin.succ))
          (hb' ▸ hmem2 (xs ∘ Fin.succ))).mp hm).trans (by rw [ha', hb'])) <|
      IsDef.ex (IsDef.ex ((hdef1.relabel (Fin.cases 1 (fun i ↦ i.succ.succ.succ))).and
        ((hdef2.relabel (Fin.cases 0 (fun i ↦ i.succ.succ.succ))).and
          (hdMul.relabel ![1, 0, 2]))))
  | or φ ψ ihφ ihψ =>
    obtain ⟨hmem1, hcong1, hdef1⟩ := ihφ
    obtain ⟨hmem2, hcong2, hdef2⟩ := ihψ
    have hrel2 : ∀ {m : ℕ} (a b : M) (xs : Fin (m + 1) → M) (k : Fin (m + 3)),
        ((Matrix.vecCons b (Matrix.vecCons a xs) ∘ Fin.cases k (fun i ↦ i.succ.succ.succ)) ∘
          Fin.succ) = xs ∘ Fin.succ := fun a b xs k ↦ funext fun j ↦ by simp
    refine ⟨fun x ↦ bAdd_mem hB hM (hmem1 x) (hmem2 x),
      fun x y hxy ↦ by simp [bvEvalM, hcong1 x y hxy, hcong2 x y hxy], ?_⟩
    refine IsDef.congr (fun xs ↦ by
      simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h0
        have h1B := hmem1 (xs ∘ Fin.succ)
        have h2B := hmem2 (xs ∘ Fin.succ)
        exact ⟨⟨_, htr.mem_of_mem hbM h1B⟩, ⟨_, htr.mem_of_mem hbM h2B⟩,
          congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 _ _ xs 1).symm,
          congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 _ _ xs 0).symm,
          (isBAdd_iff hB hM h1B h2B).mpr h0⟩
      · rintro ⟨a, b, ha, hb, hj⟩
        have ha' : a.1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ) :=
          ha.trans (congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 a b xs 1))
        have hb' : b.1 = bvEvalM M bSet leB bZero bOne ψ (xs ∘ Fin.succ) :=
          hb.trans (congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 a b xs 0))
        exact ((isBAdd_iff hB hM (ha' ▸ hmem1 (xs ∘ Fin.succ))
          (hb' ▸ hmem2 (xs ∘ Fin.succ))).mp hj).trans (by rw [ha', hb'])) <|
      IsDef.ex (IsDef.ex ((hdef1.relabel (Fin.cases 1 (fun i ↦ i.succ.succ.succ))).and
        ((hdef2.relabel (Fin.cases 0 (fun i ↦ i.succ.succ.succ))).and
          (hdAdd.relabel ![1, 0, 2]))))
  | imp φ ψ ihφ ihψ =>
    obtain ⟨hmem1, hcong1, hdef1⟩ := ihφ
    obtain ⟨hmem2, hcong2, hdef2⟩ := ihψ
    have hrel2 : ∀ {m : ℕ} (a b : M) (xs : Fin (m + 1) → M) (k : Fin (m + 3)),
        ((Matrix.vecCons b (Matrix.vecCons a xs) ∘ Fin.cases k (fun i ↦ i.succ.succ.succ)) ∘
          Fin.succ) = xs ∘ Fin.succ := fun a b xs k ↦ funext fun j ↦ by simp
    refine ⟨fun x ↦ bAdd_mem hB hM (bNeg_mem hB (hmem1 x)) (hmem2 x),
      fun x y hxy ↦ by simp [bvEvalM, hcong1 x y hxy, hcong2 x y hxy], ?_⟩
    refine IsDef.congr (fun xs ↦ by
      simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h0
        have h1B := hmem1 (xs ∘ Fin.succ)
        have h2B := hmem2 (xs ∘ Fin.succ)
        exact ⟨⟨_, htr.mem_of_mem hbM h1B⟩, ⟨_, htr.mem_of_mem hbM h2B⟩,
          congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 _ _ xs 1).symm,
          congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 _ _ xs 0).symm,
          (isBHimp_iff hB hM h1B h2B).mpr h0⟩
      · rintro ⟨a, b, ha, hb, hh⟩
        have ha' : a.1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ) :=
          ha.trans (congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel2 a b xs 1))
        have hb' : b.1 = bvEvalM M bSet leB bZero bOne ψ (xs ∘ Fin.succ) :=
          hb.trans (congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel2 a b xs 0))
        exact ((isBHimp_iff hB hM (ha' ▸ hmem1 (xs ∘ Fin.succ))
          (hb' ▸ hmem2 (xs ∘ Fin.succ))).mp hh).trans (by rw [ha', hb']; rfl)) <|
      IsDef.ex (IsDef.ex ((hdef1.relabel (Fin.cases 1 (fun i ↦ i.succ.succ.succ))).and
        ((hdef2.relabel (Fin.cases 0 (fun i ↦ i.succ.succ.succ))).and
          ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![1, 0, 2]))))
  | iff φ ψ ihφ ihψ =>
    obtain ⟨hmem1, hcong1, hdef1⟩ := ihφ
    obtain ⟨hmem2, hcong2, hdef2⟩ := ihψ
    have hrel4 : ∀ {m : ℕ} (a b h1 h2 : M) (xs : Fin (m + 1) → M) (k : Fin (m + 5)),
        ((Matrix.vecCons h2 (Matrix.vecCons h1 (Matrix.vecCons b (Matrix.vecCons a xs))) ∘
          Fin.cases k (fun i ↦ i.succ.succ.succ.succ.succ)) ∘ Fin.succ) = xs ∘ Fin.succ :=
      fun a b h1 h2 xs k ↦ funext fun j ↦ by simp
    refine ⟨fun x ↦ bMul_mem hB hM (bAdd_mem hB hM (bNeg_mem hB (hmem1 x)) (hmem2 x))
        (bAdd_mem hB hM (bNeg_mem hB (hmem2 x)) (hmem1 x)),
      fun x y hxy ↦ by simp [bvEvalM, hcong1 x y hxy, hcong2 x y hxy], ?_⟩
    refine IsDef.congr (fun xs ↦ by
      simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h0
        have h1B := hmem1 (xs ∘ Fin.succ)
        have h2B := hmem2 (xs ∘ Fin.succ)
        have h12 := bHimp_mem hB hM h1B h2B
        have h21 := bHimp_mem hB hM h2B h1B
        have hm0 : IsBMul bSet leB _ _ (xs 0).1 := (isBMul_iff hB hM h12 h21).mpr h0
        exact ⟨⟨_, htr.mem_of_mem hbM h1B⟩, ⟨_, htr.mem_of_mem hbM h2B⟩,
          ⟨_, htr.mem_of_mem hbM h12⟩, ⟨_, htr.mem_of_mem hbM h21⟩,
          congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel4 _ _ _ _ xs 3).symm,
          congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel4 _ _ _ _ xs 2).symm,
          (isBHimp_iff hB hM h1B h2B).mpr rfl,
          (isBHimp_iff hB hM h2B h1B).mpr rfl, hm0⟩
      · rintro ⟨a, b, h1, h2, ha, hb, hh1, hh2, hm⟩
        have ha' : a.1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ) :=
          ha.trans (congrArg (bvEvalM M bSet leB bZero bOne φ) (hrel4 a b h1 h2 xs 3))
        have hb' : b.1 = bvEvalM M bSet leB bZero bOne ψ (xs ∘ Fin.succ) :=
          hb.trans (congrArg (bvEvalM M bSet leB bZero bOne ψ) (hrel4 a b h1 h2 xs 2))
        have haB : a.1 ∈ bSet := ha' ▸ hmem1 (xs ∘ Fin.succ)
        have hbB : b.1 ∈ bSet := hb' ▸ hmem2 (xs ∘ Fin.succ)
        have hh1' := (isBHimp_iff hB hM haB hbB).mp hh1
        have hh2' := (isBHimp_iff hB hM hbB haB).mp hh2
        have hm' := (isBMul_iff hB hM (bHimp_mem hB hM haB hbB)
          (bHimp_mem hB hM hbB haB)).mp (hh1' ▸ hh2' ▸ hm)
        exact hm'.trans (by rw [ha', hb']; rfl)) <|
      IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
        (hdef1.relabel (Fin.cases 3 (fun i ↦ i.succ.succ.succ.succ.succ))).and <|
        (hdef2.relabel (Fin.cases 2 (fun i ↦ i.succ.succ.succ.succ.succ))).and <|
        ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![3, 2, 1]).and <|
        ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![2, 3, 0]).and
        (hdMul.relabel ![1, 0, 4]))))
  | @all m φ ih =>
    obtain ⟨hmem, hcong, hdef⟩ := ih
    have hdSet : IsDef M (m + 1) fun xs ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        (xs 0).1 = bvEvalM M bSet leB bZero bOne φ (Fin.snoc (xs ∘ Fin.succ) a) :=
      IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero]
        refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
        have hsnoc : ((Matrix.vecCons a xs) ∘
            Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘ Fin.succ =
            Fin.snoc (xs ∘ Fin.succ) a :=
          funext fun k ↦ Fin.lastCases (by simp [-Fin.succ_last]) (fun j ↦ by simp) k
        exact iff_of_eq (by
          change ((xs 0).1 = bvEvalM M bSet leB bZero bOne φ (Fin.snoc (xs ∘ Fin.succ) a)) =
            ((Matrix.vecCons a xs 1).1 = bvEvalM M bSet leB bZero bOne φ
              (((Matrix.vecCons a xs) ∘ Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘
                Fin.succ))
          rw [hsnoc]; rfl)) <|
        IsDef.ex ((hdFN.relabel ![0]).and
          (hdef.relabel (Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0))))
    have hSM : ∀ x, bSet.sep (fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a)) ∈ M := fun x ↦
      hM.sep_mem_param (P := fun y b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc y a)) hbM hdSet x
    refine ⟨fun x ↦ bInf_mem hB hM (hSM x) ZFSet.sep_subset, fun x y hxy ↦ ?_, ?_⟩
    · simp only [bvEvalM]
      congr 1; ext b
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
      rw [hcong (Fin.snoc x a) (Fin.snoc y a) (fun i ↦ Fin.lastCases
        (by simpa using bvEqM_refl hM hB a.1 a.2) (fun j ↦ by simpa using hxy j) i)]
    · have hdGLB : IsDef M 2 fun xs ↦ IsModelGLB bSet leB (xs 0).1 (xs 1).1 :=
        IsDef.congr (fun xs ↦ by
          simp only [IsModelGLB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine and_congr_right fun _ ↦ and_congr
            ⟨fun h a ha ↦ h a.1 ha, fun h x hx ↦ h ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx⟩
            ⟨fun h a ha hu ↦ h a.1 ha fun x hx ↦ hu ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx,
              fun h u hu hle ↦ h ⟨u, htr.mem_of_mem hbM hu⟩ hu fun a ha ↦ hle a.1 ha⟩) <|
        (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
        ((IsDef.all ((IsDef.of_mem 0 1).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0))).and
          (IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
            ((IsDef.all ((IsDef.of_mem 0 2).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 1 0))).imp
              (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2)))))
      refine IsDef.congr (fun xs ↦ by
        simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · intro heq0
          let S : M := ⟨bSet.sep _, hSM (xs ∘ Fin.succ)⟩
          have hSsub : S.1 ⊆ bSet := by dsimp [S]; exact ZFSet.sep_subset
          exact ⟨S, rfl, heq0 ▸ isModelGLB_bInf hB hM S.2 hSsub⟩
        · rintro ⟨S, hSeq, hglb⟩
          simp only [Fin.cases_zero, Matrix.cons_val_zero] at hSeq
          rw [hSeq] at hglb
          exact (bInf_eq_of_isModelGLB hB hglb).symm) <|
        IsDef.ex (((hM.isDef_eq_sep (P := fun y b ↦ ∃ a : M,
          IsFunctionalName (bPoset bSet bZero) a.1 ∧
            b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc y a)) hbM hdSet).relabel
          (Fin.cases 0 (fun i ↦ i.succ.succ))).and (hdGLB.relabel ![0, 1]))
  | @ex m φ ih =>
    obtain ⟨hmem, hcong, hdef⟩ := ih
    have hdSet : IsDef M (m + 1) fun xs ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        (xs 0).1 = bvEvalM M bSet leB bZero bOne φ (Fin.snoc (xs ∘ Fin.succ) a) :=
      IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero]
        refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
        have hsnoc : ((Matrix.vecCons a xs) ∘
            Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘ Fin.succ =
            Fin.snoc (xs ∘ Fin.succ) a :=
          funext fun k ↦ Fin.lastCases (by simp [-Fin.succ_last]) (fun j ↦ by simp) k
        exact iff_of_eq (by
          change ((xs 0).1 = bvEvalM M bSet leB bZero bOne φ (Fin.snoc (xs ∘ Fin.succ) a)) =
            ((Matrix.vecCons a xs 1).1 = bvEvalM M bSet leB bZero bOne φ
              (((Matrix.vecCons a xs) ∘ Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘
                Fin.succ))
          rw [hsnoc]; rfl)) <|
        IsDef.ex ((hdFN.relabel ![0]).and
          (hdef.relabel (Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0))))
    have hSM : ∀ x, bSet.sep (fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a)) ∈ M := fun x ↦
      hM.sep_mem_param (P := fun y b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
        b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc y a)) hbM hdSet x
    refine ⟨fun x ↦ bSup_mem hB (hSM x) ZFSet.sep_subset, fun x y hxy ↦ ?_, ?_⟩
    · simp only [bvEvalM]
      congr 1; ext b
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
      rw [hcong (Fin.snoc x a) (Fin.snoc y a) (fun i ↦ Fin.lastCases
        (by simpa using bvEqM_refl hM hB a.1 a.2) (fun j ↦ by simpa using hxy j) i)]
    · have hdLUB : IsDef M 2 fun xs ↦ IsModelLUB bSet leB (xs 0).1 (xs 1).1 :=
        IsDef.congr (fun xs ↦ by
          simp only [IsModelLUB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine and_congr_right fun _ ↦ and_congr
            ⟨fun h a ha ↦ h a.1 ha, fun h x hx ↦ h ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx⟩
            ⟨fun h a ha hu ↦ h a.1 ha fun x hx ↦ hu ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx,
              fun h u hu hle ↦ h ⟨u, htr.mem_of_mem hbM hu⟩ hu fun a ha ↦ hle a.1 ha⟩) <|
        (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
        ((IsDef.all ((IsDef.of_mem 0 1).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2))).and
          (IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
            ((IsDef.all ((IsDef.of_mem 0 2).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1))).imp
              (isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0)))))
      refine IsDef.congr (fun xs ↦ by
        simp only [bvEvalM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · intro heq0
          let S : M := ⟨bSet.sep _, hSM (xs ∘ Fin.succ)⟩
          have hSsub : S.1 ⊆ bSet := by dsimp [S]; exact ZFSet.sep_subset
          exact ⟨S, rfl, heq0 ▸ isModelLUB_bSup hB S.2 hSsub⟩
        · rintro ⟨S, hSeq, hlub⟩
          simp only [Fin.cases_zero, Matrix.cons_val_zero] at hSeq
          rw [hSeq] at hlub
          exact (bSup_eq_of_isModelLUB hB hlub).symm) <|
        IsDef.ex (((hM.isDef_eq_sep (P := fun y b ↦ ∃ a : M,
          IsFunctionalName (bPoset bSet bZero) a.1 ∧
            b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc y a)) hbM hdSet).relabel
          (Fin.cases 0 (fun i ↦ i.succ.succ))).and (hdLUB.relabel ![0, 1]))

theorem bvEvalM_mem_bSet {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {n : ℕ} (φ : SetFormula n) (x : Fin n → M) :
    bvEvalM M bSet leB bZero bOne φ x ∈ bSet :=
  (bvEvalM_props hM hB φ).1 x

theorem bvEvalM_congr {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {n : ℕ} (φ : SetFormula n) {x y : Fin n → M}
    (hxy : ∀ i, bvEqM bSet leB bZero bOne (x i).1 (y i).1 = bOne) :
    bvEvalM M bSet leB bZero bOne φ x = bvEvalM M bSet leB bZero bOne φ y :=
  (bvEvalM_props hM hB φ).2.1 x y hxy

theorem isDef_bvEvalM {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {n : ℕ} (φ : SetFormula n) :
    IsDef M (n + 1) (fun xs ↦ (xs 0).1 = bvEvalM M bSet leB bZero bOne φ (xs ∘ Fin.succ)) :=
  (bvEvalM_props hM hB φ).2.2

/-- Quantifying over `M^B_fun` agrees with quantifying over `V^B` (`(bSet \ {bZero})`-names in
`M` and all `(bSet)`-names via pruning and retraction) inside `bvEvalM`. -/
theorem bvEvalM_all_eq_pName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {n : ℕ} (φ : SetFormula (n + 1)) (x : Fin n → M) :
    let Sfn := bSet.sep fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
      b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a)
    let Sp := bSet.sep fun b ↦ ∃ a : M, IsPName (bPoset bSet bZero) a.1 ∧
      b = bvEvalM M bSet leB bZero bOne φ (Fin.snoc x a)
    Sfn = Sp := by
  ext b
  simp only [ZFSet.mem_sep]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, hfn, hb⟩ ↦ ⟨a, hfn.isPName, hb⟩, fun ⟨a, hp, hb⟩ ↦ ?_⟩
  let ar : M := ⟨retractName bSet leB bZero a.1,
    (IsZFModel.retractName_mem_and_def hM hB).1 _ a.2⟩
  refine ⟨ar, retractName_isFunctionalName hM hB a.1 a.2, ?_⟩
  rw [hb]
  exact bvEvalM_congr hM hB φ fun i ↦ Fin.lastCases
    (by simpa [ar] using bvEqM_retractName_eq_bOne hM hB a.1 a.2 hp)
    (fun j ↦ by simpa using bvEqM_refl hM hB (x j).1 (x j).2) i

/-- **Lemma `pricipiodomaximo`** inside `M` (`main.tex` L596–610): for any functional `B`-name
`u ∈ M^B_fun`, `⋁_{t ∈ dom(u)} u(t) = ⋁_{t ∈ M^B_fun} ‖t ∈ u‖_B`. -/
theorem bvMemM_maxPrinciple {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {u : ZFSet.{u}} (huM : u ∈ M) (huFn : IsFunctionalName (bPoset bSet bZero) u) :
    let valSet := bSet.sep fun b ↦ ∃ t : ZFSet.{u}, ZFSet.pair t b ∈ u
    let memSet := bSet.sep fun b ↦ ∃ t ∈ M, IsFunctionalName (bPoset bSet bZero) t ∧
      b = bvMemM bSet leB bZero bOne t u
    valSet ∈ M ∧ memSet ∈ M ∧
    bSup bSet leB bZero valSet = bSup bSet leB bZero memSet := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hbpM := (hB.bPoset_mem hM).1
  have hdFN := isDef_isFunctionalName hM hbpM
  have hdMem := isDef_bvMemM hM hB
  let valSet := bSet.sep fun b ↦ ∃ t : ZFSet.{u}, ZFSet.pair t b ∈ u
  let memSet := bSet.sep fun b ↦ ∃ t ∈ M, IsFunctionalName (bPoset bSet bZero) t ∧
    b = bvMemM bSet leB bZero bOne t u
  have hvalM : valSet ∈ M :=
    (IsDef.ex (isDef_pairMem_const hM ⟨u, huM⟩ 0 1)).congr (fun _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem huM ht)⟩, ht⟩,
        fun ⟨t, ht⟩ ↦ ⟨t.1, ht⟩⟩) |>.sep_mem htr hM.satisfiesComprehension hbM
  have hmemM : memSet ∈ M :=
    (IsDef.ex ((hdFN.relabel ![0]).and (((hdMem.relabel ![1, 0, 2]).fix ⟨u, huM⟩).relabel
      ![0, 1]))).congr (fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨t, htM, hfn, hbv⟩ ↦ ⟨⟨t, htM⟩, hfn, hbv⟩,
        fun ⟨t, hfn, hbv⟩ ↦ ⟨t.1, t.2, hfn, hbv⟩⟩) |>.sep_mem htr hM.satisfiesComprehension hbM
  refine ⟨hvalM, hmemM, bLe_antisymm hB (bSup_mem hB hvalM ZFSet.sep_subset)
    (bSup_mem hB hmemM ZFSet.sep_subset) ?_ ?_⟩
  · refine bSup_le hB hvalM ZFSet.sep_subset (bSup_mem hB hmemM ZFSet.sep_subset) fun b hb ↦ ?_
    obtain ⟨hbB, t, htb⟩ := ZFSet.mem_sep.mp hb
    have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem huM htb)
    obtain ⟨_, _, heq, hbpos, htFn⟩ := (isFunctionalName_iff.mp huFn).2 (ZFSet.pair t b) htb
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
    have hmemB := bvMemM_mem_bSet hM hB htM huM
    have hle_mem : ZFSet.pair b (bvMemM bSet leB bZero bOne t u) ∈ leB := by
      rw [bvMemM_unfold]
      refine bLe_trans hB hbB (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hbB)
        (bSup_mem hB (sep_bvMemM_mem hM hB htM huM) ZFSet.sep_subset) ?_
        (le_bSup hB (sep_bvMemM_mem hM hB htM huM) ZFSet.sep_subset
          (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bvEqM_mem_bSet hM hB htM htM) hbB,
            t, b, htb, hbB, rfl⟩))
      rw [bvEqM_refl hM hB t htM, bOne_bMul hB hM hbB]
      exact bLe_refl hB hbB
    exact bLe_trans hB hbB hmemB (bSup_mem hB hmemM ZFSet.sep_subset) hle_mem
      (le_bSup hB hmemM ZFSet.sep_subset (ZFSet.mem_sep.mpr ⟨hmemB, t, htM, htFn, rfl⟩))
  · refine bSup_le hB hmemM ZFSet.sep_subset (bSup_mem hB hvalM ZFSet.sep_subset) fun b hb ↦ ?_
    obtain ⟨_, t, htM, _, rfl⟩ := ZFSet.mem_sep.mp hb
    rw [bvMemM_unfold]
    refine bSup_le hB (sep_bvMemM_mem hM hB htM huM) ZFSet.sep_subset
      (bSup_mem hB hvalM ZFSet.sep_subset) fun m hm ↦ ?_
    obtain ⟨_, r, s, hrs, hsB, rfl⟩ := ZFSet.mem_sep.mp hm
    have hrM : r ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem huM hrs)
    exact bLe_trans hB (bMul_mem hB hM (bvEqM_mem_bSet hM hB htM hrM) hsB) hsB
      (bSup_mem hB hvalM ZFSet.sep_subset)
      (bMul_le_right hB hM (bvEqM_mem_bSet hM hB htM hrM) hsB)
      (le_bSup hB hvalM ZFSet.sep_subset (ZFSet.mem_sep.mpr ⟨hsB, r, hrs⟩))

/-- **Lemma `pricipiodomaximo`** (`main.tex` L596–610) on Scott–Solovay's `BVSet B`:
`⨆ t : u.dom, u.val t = ⨆ t : BVSet B, ‖t ∈ u‖`. -/
theorem maxPrinciple_iSup {B : Type*} [CompleteBooleanAlgebra B] (u : BVSet.{u, _} B) :
    (⨆ i : u.dom, u.val i) = ⨆ t : BVSet.{u, _} B, BVSet.bvMem t u := by
  refine le_antisymm (iSup_le fun i ↦ le_iSup_of_le (u.elem i) (BVSet.val_le_bvMem_elem u i)) ?_
  refine iSup_le fun t ↦ ?_
  rw [BVSet.bvMem_eq_iSup]
  exact iSup_mono fun i ↦ inf_le_left


end Papers.arxiv_2605_26896
