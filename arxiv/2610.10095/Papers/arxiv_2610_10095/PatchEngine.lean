module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Lesmana, Theodore Tjugiarto, "Making
   Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$", arXiv:2610.10095,
   https://arxiv.org/abs/2610.10095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10095.Tripling

/-!
# Symbolic Affine Patch Verification Engine

Formalizes the symbolic linear-in-`q` verification framework used in Appendix C
(`amsd_v2_revised.tex`, `arXiv:2610.10095v2`) to prove under
standard Lean axioms that parametric residue-offset patches are valid simultaneously for all
`q ≥ qMin`.

## Main declarations

- `Papers.arxiv_2610_10095.LinExpr`, `LinExpr.eval`, `PatchStep`: affine expressions
  `cq * q + c0` and symbolic patch steps.
- `Papers.arxiv_2610_10095.removedExprs`, `linDisjoint`, `linInKept`, `linAvail`,
  `linOpValid`, `patchTargetExprs`, `checkPatchSpecSteps`, `checkPatchSpec`: executable symbolic
  soundness checker over all `q ≥ qMin`.
- `Papers.arxiv_2610_10095.linDisjoint_sound`, `linInKept_sound`, `linAvail_sound`,
  `linOpValid_sound`, `triplingState_drop_props`, `runMoves_of_checkPatchSpec`: soundness theorems
  for verified symbolic patches.

## Source correspondence

- Appendix C: `LinExpr`, `PatchStep`, `removedExprs`,
  `linInKept_sound`, `linAvail_sound`, `linOpValid_sound`, `triplingState_drop_props`,
  `runMoves_of_checkPatchSpec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Symbolic affine expression `cq * q + c0` in the parameter `q`. -/
@[ext]
structure LinExpr where
  /-- Coefficient of `q`. -/
  cq : ℤ
  /-- Constant term. -/
  c0 : ℤ
  deriving DecidableEq, Repr

/-- Evaluates the affine expression `e` at integer `q`. -/
def LinExpr.eval (e : LinExpr) (q : ℤ) : ℤ := e.cq * q + e.c0

theorem LinExpr.eval_def (e : LinExpr) (q : ℤ) :
    e.eval q = e.cq * q + e.c0 := rfl

@[simp]
theorem LinExpr.eval_mk (a b q : ℤ) : LinExpr.eval ⟨a, b⟩ q = a * q + b := rfl

/-- Symbolic move `(a, b)` expected to yield `res` in a parametric patch. -/
@[ext]
structure PatchStep where
  /-- First operand expression. -/
  a : LinExpr
  /-- Second operand expression. -/
  b : LinExpr
  /-- Expected result expression. -/
  res : LinExpr
  deriving DecidableEq, Repr

/-- Symbolic expressions removed from `{1, ..., 3 * P}` when deleting the final `d` rounds
(`d = 1` or `d = 2`) of tripling for `P = 4 * q + 2`. -/
def removedExprs (d : ℕ) : List LinExpr :=
  match d with
  | 1 => [⟨4, 3⟩, ⟨6, 5⟩, ⟨6, 6⟩, ⟨6, 7⟩]
  | 2 => [⟨4, 3⟩, ⟨4, 4⟩, ⟨6, 5⟩, ⟨6, 6⟩, ⟨6, 7⟩, ⟨6, 8⟩, ⟨6, 9⟩, ⟨6, 10⟩]
  | _ => []

/-- Executable sufficient check that `e.eval q ≠ r.eval q` for all `q ≥ qMin`. -/
def linDisjoint (qMin : ℤ) (e r : LinExpr) : Bool :=
  (e.cq == r.cq && e.c0 != r.c0) ||
    (decide (e.cq < r.cq) && decide (e.eval qMin < r.eval qMin)) ||
    (decide (r.cq < e.cq) && decide (r.eval qMin < e.eval qMin))

/-- Soundness of `linDisjoint`: if `linDisjoint qMin e r = true` and `qMin ≤ q`, then
`e.eval q ≠ r.eval q`. -/
theorem linDisjoint_sound {qMin q : ℤ} {e r : LinExpr}
    (hdisj : linDisjoint qMin e r = true) (hq : qMin ≤ q) :
    e.eval q ≠ r.eval q := by
  simp only [linDisjoint, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hdisj
  rcases hdisj with (⟨hcq, hc0⟩ | ⟨hlt_c, hlt_v⟩) | ⟨hlt_c, hlt_v⟩
  · rw [LinExpr.eval_def, LinExpr.eval_def, hcq]
    omega
  · rw [LinExpr.eval_def, LinExpr.eval_def] at hlt_v ⊢
    have hmul : (r.cq - e.cq) * qMin ≤ (r.cq - e.cq) * q :=
      Int.mul_le_mul_of_nonneg_left hq (by omega)
    rw [sub_mul, sub_mul] at hmul
    omega
  · rw [LinExpr.eval_def, LinExpr.eval_def] at hlt_v ⊢
    have hmul : (e.cq - r.cq) * qMin ≤ (e.cq - r.cq) * q :=
      Int.mul_le_mul_of_nonneg_left hq (by omega)
    rw [sub_mul, sub_mul] at hmul
    omega

/-- Executable check that `e.eval q` lies in the kept tripling state after dropping `d` rounds
for all `q ≥ qMin` (when `d ∈ {1, 2}` and `2 ≤ qMin`). -/
def linInKept (qMin : ℤ) (d : ℕ) (e : LinExpr) : Bool :=
  decide (0 ≤ e.cq) && decide (1 ≤ e.eval qMin) && decide (e.cq ≤ 12) &&
    decide (e.eval qMin ≤ 12 * qMin + 6) &&
    (removedExprs d).all (fun r => linDisjoint qMin e r)

/-- Soundness of `linInKept`: for `d ∈ {1, 2}`, `2 ≤ qMin`, and `qMin ≤ q`, `e.eval q` lies in
`triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)`. -/
theorem linInKept_sound {qMin : ℤ} {d : ℕ} {e : LinExpr}
    (hkept : linInKept qMin d e = true) (hd : d = 1 ∨ d = 2) (hqMin : 2 ≤ qMin)
    {q : ℕ} (hq : qMin ≤ (q : ℤ)) :
    e.eval q ∈ triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) := by
  simp only [linInKept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hkept
  rcases hkept with ⟨⟨⟨⟨hcq0, hev1⟩, hcq12⟩, hevhi⟩, hdisj⟩
  have hdiff1 : e.cq * qMin ≤ e.cq * (q : ℤ) := Int.mul_le_mul_of_nonneg_left hq hcq0
  have hdiff2 : (12 - e.cq) * qMin ≤ (12 - e.cq) * (q : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hq (by omega)
  have hev_lo : 1 ≤ e.eval q := by
    rw [LinExpr.eval_def] at hev1 ⊢
    omega
  have hev_hi : e.eval q ≤ 12 * (q : ℤ) + 6 := by
    rw [LinExpr.eval_def] at hevhi ⊢
    rw [sub_mul, sub_mul] at hdiff2
    omega
  have hq2 : 2 ≤ q := by omega
  rcases hd with rfl | rfl
  · rw [triplingState_drop_one (P := 4 * q + 2) (q := q) rfl hq2]
    have hnot : ∀ r ∈ removedExprs 1, e.eval q ≠ r.eval q := fun r hr =>
      linDisjoint_sound (hdisj r hr) hq
    simp only [removedExprs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, LinExpr.eval_mk] at hnot
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or]
    push_cast
    exact ⟨⟨hev_lo, by omega⟩, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  · rw [triplingState_drop_two (P := 4 * q + 2) (q := q) rfl hq2]
    have hnot : ∀ r ∈ removedExprs 2, e.eval q ≠ r.eval q := fun r hr =>
      linDisjoint_sound (hdisj r hr) hq
    simp only [removedExprs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, LinExpr.eval_mk] at hnot
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or]
    push_cast
    exact ⟨⟨hev_lo, by omega⟩, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1,
      hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2⟩

/-- Executable check that `e.eval q` is available for all `q ≥ qMin` either from the kept
tripling state, from an earlier symbolic patch result in `made`, or by splitting `q = qMin` (via
`made`) against `q ≥ qMin + 1` (via `linInKept`). -/
def linAvail (qMin : ℤ) (d : ℕ) (made : List LinExpr) (e : LinExpr) : Bool :=
  linInKept qMin d e || made.contains e ||
    (made.any (fun m => m.eval qMin == e.eval qMin) && linInKept (qMin + 1) d e)

/-- Soundness of `linAvail`: if `linAvail qMin d made e = true` and `s` contains both the kept
tripling state and every evaluation of `made`, then `e.eval q ∈ s`. -/
theorem linAvail_sound {qMin : ℤ} {d : ℕ} {made : List LinExpr} {e : LinExpr} {q : ℕ}
    {s : Finset ℤ}
    (hav : linAvail qMin d made e = true) (hd : d = 1 ∨ d = 2) (hqMin : 2 ≤ qMin)
    (hq : qMin ≤ (q : ℤ))
    (hinit : triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) ⊆ s)
    (hmade : ∀ m ∈ made, m.eval q ∈ s) :
    e.eval q ∈ s := by
  simp only [linAvail, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hav
  rcases hav with (hkept | hmem) | ⟨⟨m, hm_mem, hm_eq⟩, hkept1⟩
  · exact hinit (linInKept_sound hkept hd hqMin hq)
  · exact hmade e hmem
  · by_cases hqq : (q : ℤ) = qMin
    · have heq : e.eval q = m.eval q := by rw [hqq, hm_eq]
      rw [heq]
      exact hmade m hm_mem
    · exact hinit (linInKept_sound hkept1 hd (by omega) (by omega))

/-- Executable check that `s` satisfies the affine algebraic relation for operation `op`. -/
def linOpValid (op : Op) (s : PatchStep) : Bool :=
  match op with
  | .add => s.a.cq + s.b.cq == s.res.cq && s.a.c0 + s.b.c0 == s.res.c0
  | .sub => s.a.cq - s.b.cq == s.res.cq && s.a.c0 - s.b.c0 == s.res.c0
  | .mul =>
      (s.a.cq == 0 && s.a.c0 * s.b.cq == s.res.cq && s.a.c0 * s.b.c0 == s.res.c0) ||
        (s.b.cq == 0 && s.a.cq * s.b.c0 == s.res.cq && s.a.c0 * s.b.c0 == s.res.c0)
  | .div =>
      s.b.cq == 0 && decide (0 < s.b.c0) &&
        s.a.cq == s.b.c0 * s.res.cq && s.a.c0 == s.b.c0 * s.res.c0

/-- Soundness of `linOpValid`: when `s.res.eval q` is positive for `q ≥ qMin`, applying `op` to
`(s.a.eval q, s.b.eval q)` yields `some (s.res.eval q)`. -/
theorem linOpValid_sound {qMin q : ℤ} {op : Op} {s : PatchStep}
    (hop : linOpValid op s = true) (hcq : 0 ≤ s.res.cq) (hpos : 1 ≤ s.res.eval qMin)
    (hq : qMin ≤ q) :
    op.apply? (s.a.eval q) (s.b.eval q) = some (s.res.eval q) := by
  have hmul_pos : s.res.cq * qMin ≤ s.res.cq * q := Int.mul_le_mul_of_nonneg_left hq hcq
  have hres_pos : 0 < s.res.eval q := by
    rw [LinExpr.eval_def] at hpos ⊢
    omega
  cases op with
  | add =>
    simp only [linOpValid, Bool.and_eq_true, beq_iff_eq] at hop
    rw [Op.apply?_add, LinExpr.eval_def, LinExpr.eval_def, LinExpr.eval_def]
    rcases hop with ⟨hcq_eq, hc0_eq⟩
    congr 1
    rw [← hcq_eq, ← hc0_eq, add_mul]
    omega
  | sub =>
    simp only [linOpValid, Bool.and_eq_true, beq_iff_eq] at hop
    rw [Op.apply?_sub, LinExpr.eval_def, LinExpr.eval_def, LinExpr.eval_def]
    rcases hop with ⟨hcq_eq, hc0_eq⟩
    congr 1
    rw [← hcq_eq, ← hc0_eq, sub_mul]
    omega
  | mul =>
    simp only [linOpValid, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
    rw [Op.apply?_mul, LinExpr.eval_def, LinExpr.eval_def, LinExpr.eval_def]
    congr 1
    rcases hop with ⟨⟨ha0, hcq_eq⟩, hc0_eq⟩ | ⟨⟨hb0, hcq_eq⟩, hc0_eq⟩
    · rw [ha0, zero_mul, zero_add, mul_add, ← mul_assoc, hcq_eq, hc0_eq]
    · rw [hb0, zero_mul, zero_add, add_mul, mul_right_comm, hcq_eq, hc0_eq]
  | div =>
    simp only [linOpValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
    rcases hop with ⟨⟨⟨hb0, hbpos⟩, hcq_eq⟩, hc0_eq⟩
    refine Op.apply?_div_exact ?_ hres_pos ?_
    · rw [LinExpr.eval_def, hb0, zero_mul, zero_add]
      omega
    · rw [LinExpr.eval_def, LinExpr.eval_def, LinExpr.eval_def, hb0, zero_mul, zero_add,
        hcq_eq, hc0_eq, mul_add, mul_assoc]

/-- Target symbolic expressions required after replacing the last `d` tripling rounds with a
patch of offset `c`: the `4 * d` removed expressions together with `T + 1, ..., T + c`. -/
def patchTargetExprs (d c : ℕ) : List LinExpr :=
  removedExprs d ++ (List.range c).map (fun i => ⟨12, 7 + (i : ℤ)⟩)

/-- Executes symbolic verification of a patch step list starting at extension step `step` with
already-constructed symbolic expressions `made`. -/
def checkPatchSpecSteps (qMin : ℤ) (d step : ℕ) (made : List LinExpr) :
    List PatchStep → Option (List LinExpr)
  | [] => some made
  | s :: rest =>
      if linAvail qMin d made s.a && linAvail qMin d made s.b &&
          linOpValid (Op.cycle 1 step) s &&
          decide (0 ≤ s.res.cq) && decide (1 ≤ s.res.eval qMin) then
        checkPatchSpecSteps qMin d (step + 1) (s.res :: made) rest
      else none

/-- Complete executable soundness check for a symbolic patch `specs` of offset `c` deleting `d`
rounds for all `q ≥ qMin` (`d ∈ {1, 2}` and `2 ≤ qMin`). -/
def checkPatchSpec (qMin : ℤ) (c d : ℕ) (specs : List PatchStep) : Bool :=
  (d == 1 || d == 2) && decide (2 ≤ qMin) && (specs.length == 4 * d + c) &&
    match checkPatchSpecSteps qMin d 0 [] specs with
    | some finalMade => (patchTargetExprs d c).all (fun t => finalMade.contains t)
    | none => false

/-- Any patch verified by `checkPatchSpec` has `d = 1` or `d = 2`. -/
theorem deletedRounds_of_checkPatchSpec {qMin : ℤ} {c d : ℕ} {specs : List PatchStep}
    (hcheck : checkPatchSpec qMin c d specs = true) :
    d = 1 ∨ d = 2 := by
  simp only [checkPatchSpec, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
  exact hcheck.1.1.1

/-- Any patch verified by `checkPatchSpec` has length `4 * d + c`. -/
theorem length_of_checkPatchSpec {qMin : ℤ} {c d : ℕ} {specs : List PatchStep}
    (hcheck : checkPatchSpec qMin c d specs = true) :
    specs.length = 4 * d + c := by
  simp only [checkPatchSpec, Bool.and_eq_true, beq_iff_eq] at hcheck
  exact hcheck.1.2

/-- Any patch verified by `checkPatchSpec` satisfies `2 ≤ qMin`. -/
theorem qMin_le_of_checkPatchSpec {qMin : ℤ} {c d : ℕ} {specs : List PatchStep}
    (hcheck : checkPatchSpec qMin c d specs = true) :
    2 ≤ qMin := by
  simp only [checkPatchSpec, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact hcheck.1.1.2

private theorem runMoves_checkPatchSpecSteps {qMin : ℤ} {d : ℕ} (hd : d = 1 ∨ d = 2)
    (hqMin : 2 ≤ qMin) {q : ℕ} (hq : qMin ≤ (q : ℤ)) :
    ∀ (step : ℕ) (made finalMade : List LinExpr) (s : Finset ℤ) (specs : List PatchStep),
      triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) ⊆ s →
      (∀ m ∈ made, m.eval q ∈ s) →
      checkPatchSpecSteps qMin d step made specs = some finalMade →
      ∃ final,
        runMoves 1 step s (specs.map (fun st => (st.a.eval q, st.b.eval q))) = some final ∧
          s ⊆ final ∧ ∀ m ∈ finalMade, m.eval q ∈ final := by
  intro step made finalMade s specs hinit hmade hsteps
  induction specs generalizing step made s with
  | nil =>
    simp only [checkPatchSpecSteps, Option.some.injEq] at hsteps
    subst hsteps
    exact ⟨s, runMoves_nil 1 step s, Finset.Subset.rfl, hmade⟩
  | cons st rest ih =>
    simp only [checkPatchSpecSteps] at hsteps
    split_ifs at hsteps with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨ha, hb⟩, hop⟩, hcq⟩, hpos⟩
      have hma : st.a.eval q ∈ s := linAvail_sound ha hd hqMin hq hinit hmade
      have hmb : st.b.eval q ∈ s := linAvail_sound hb hd hqMin hq hinit hmade
      have happly : (Op.cycle 1 step).apply? (st.a.eval q) (st.b.eval q) = some (st.res.eval q) :=
        linOpValid_sound hop hcq hpos hq
      have hstep :
          stepMove (Op.cycle 1 step) s (st.a.eval q, st.b.eval q) =
            some (insert (st.res.eval q) s) :=
        stepMove_eq_some_of_apply hma hmb happly
      let s' := insert (st.res.eval q) s
      have hinit' : triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) ⊆ s' :=
        hinit.trans (Finset.subset_insert _ _)
      have hmade' : ∀ m ∈ st.res :: made, m.eval q ∈ s' := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hmade m hm')
      obtain ⟨final, hrun, hsub, hfin⟩ := ih (step + 1) (st.res :: made) s' hinit' hmade' hsteps
      refine ⟨final, ?_, (Finset.subset_insert _ _).trans hsub, hfin⟩
      simp only [List.map_cons]
      rw [runMoves_cons_of_step hstep]
      exact hrun

/-- Subset, cardinality, and removed-element decomposition of the kept tripling state after
dropping the final `d` rounds (`d ∈ {1, 2}`) for `P = 4 * q + 2` with `2 ≤ q`. -/
theorem triplingState_drop_props {q d : ℕ} (hq : 2 ≤ q) (hd : d = 1 ∨ d = 2) :
    triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) ⊆ Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6) ∧
      (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)).card + 4 * d = 12 * q + 6 ∧
      ∀ x ∈ Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6),
        x ∈ triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) ∨
          ∃ r ∈ removedExprs d, r.eval q = x := by
  let P : ℕ := 4 * q + 2
  have h3P : (3 * (P : ℤ)) = 12 * (q : ℤ) + 6 := by simp [P]; omega
  rcases hd with rfl | rfl
  · let R : Finset ℤ := {(P : ℤ) + 1, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7}
    have hst : triplingState P (P / 2 - 1) = Finset.Icc (1 : ℤ) (3 * P) \ R :=
      triplingState_drop_one rfl hq
    have hRsub : R ⊆ Finset.Icc (1 : ℤ) (3 * P) := by
      simp only [R, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc, P]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩
    have hRcard : R.card = 4 := by
      simp only [R]
      rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, P]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
        Finset.card_singleton]
    have hcard_eq := Finset.card_sdiff_add_card_inter (Finset.Icc (1 : ℤ) (3 * P)) R
    rw [Finset.inter_comm, Finset.inter_eq_left.mpr hRsub] at hcard_eq
    have hIcc_card : (Finset.Icc (1 : ℤ) (3 * P)).card = 12 * q + 6 := by
      rw [Int.card_Icc, h3P]
      omega
    have hcard_final : (triplingState P (P / 2 - 1)).card + 4 * 1 = 12 * q + 6 := by
      rw [hst]
      have hsdiff := hcard_eq
      rw [hRcard, hIcc_card] at hsdiff
      omega
    refine ⟨?_, hcard_final, ?_⟩
    · rw [hst, ← h3P]
      exact Finset.sdiff_subset
    · intro x hx
      rw [hst]
      by_cases hxR : x ∈ R
      · right
        simp only [R, Finset.mem_insert, Finset.mem_singleton, P] at hxR
        rcases hxR with rfl | rfl | rfl | rfl
        · exact ⟨⟨4, 3⟩, by simp [removedExprs], by simp; omega⟩
        · exact ⟨⟨6, 5⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 6⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 7⟩, by simp [removedExprs], by simp⟩
      · left
        rw [← h3P] at hx
        exact Finset.mem_sdiff.mpr ⟨hx, hxR⟩
  · let R : Finset ℤ :=
      {(P : ℤ) + 1, (P : ℤ) + 2, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6,
        6 * (q : ℤ) + 7, 6 * (q : ℤ) + 8, 6 * (q : ℤ) + 9, 6 * (q : ℤ) + 10}
    have hst : triplingState P (P / 2 - 2) = Finset.Icc (1 : ℤ) (3 * P) \ R :=
      triplingState_drop_two rfl hq
    have hRsub : R ⊆ Finset.Icc (1 : ℤ) (3 * P) := by
      simp only [R, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc, P]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hRcard : R.card = 8 := by
      simp only [R]
      rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, P]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, P]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
        Finset.card_singleton]
    have hcard_eq := Finset.card_sdiff_add_card_inter (Finset.Icc (1 : ℤ) (3 * P)) R
    rw [Finset.inter_comm, Finset.inter_eq_left.mpr hRsub] at hcard_eq
    have hIcc_card : (Finset.Icc (1 : ℤ) (3 * P)).card = 12 * q + 6 := by
      rw [Int.card_Icc, h3P]
      omega
    have hcard_final : (triplingState P (P / 2 - 2)).card + 4 * 2 = 12 * q + 6 := by
      rw [hst]
      have hsdiff := hcard_eq
      rw [hRcard, hIcc_card] at hsdiff
      omega
    refine ⟨?_, hcard_final, ?_⟩
    · rw [hst, ← h3P]
      exact Finset.sdiff_subset
    · intro x hx
      rw [hst]
      by_cases hxR : x ∈ R
      · right
        simp only [R, Finset.mem_insert, Finset.mem_singleton, P] at hxR
        rcases hxR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨4, 3⟩, by simp [removedExprs], by simp; omega⟩
        · exact ⟨⟨4, 4⟩, by simp [removedExprs], by simp; omega⟩
        · exact ⟨⟨6, 5⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 6⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 7⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 8⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 9⟩, by simp [removedExprs], by simp⟩
        · exact ⟨⟨6, 10⟩, by simp [removedExprs], by simp⟩
      · left
        rw [← h3P] at hx
        exact Finset.mem_sdiff.mpr ⟨hx, hxR⟩

/-- Main soundness theorem for the symbolic affine patch engine: any `specs` passing
`checkPatchSpec qMin c d specs` executes cleanly under `extPhase` (`shift = 1, step = 0`) from
`triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)` to `Finset.Icc 1 (12 * q + 6 + c)` for every
`q ≥ qMin`. -/
theorem runMoves_of_checkPatchSpec {qMin : ℤ} {c d : ℕ} {specs : List PatchStep}
    (hcheck : checkPatchSpec qMin c d specs = true) {q : ℕ} (hq : qMin ≤ (q : ℤ)) :
    runMoves 1 0 (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d))
      (specs.map (fun s => (s.a.eval q, s.b.eval q))) =
      some (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ))) := by
  have hd : d = 1 ∨ d = 2 := deletedRounds_of_checkPatchSpec hcheck
  have hlen : specs.length = 4 * d + c := length_of_checkPatchSpec hcheck
  simp only [checkPatchSpec, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨_, hqMin⟩, _⟩, hmatch⟩
  cases hsteps : checkPatchSpecSteps qMin d 0 [] specs with
  | none => simp [hsteps] at hmatch
  | some finalMade =>
    simp only [hsteps, List.all_eq_true, List.contains_iff_mem] at hmatch
    have hq2 : 2 ≤ q := by omega
    let init := triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)
    let target := Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ))
    obtain ⟨final, hrun, hinit_final, hfin_made⟩ :=
      runMoves_checkPatchSpecSteps hd hqMin hq 0 [] finalMade init specs Finset.Subset.rfl
        (fun _ h => by simp at h) hsteps
    obtain ⟨_, hinit_card, hinit_cov⟩ := triplingState_drop_props hq2 hd
    have hcard : init.card + (specs.map (fun s => (s.a.eval q, s.b.eval q))).length =
        target.card := by
      rw [List.length_map, hlen]
      have ht : target.card = 12 * q + 6 + c := by
        simp only [target, Int.card_Icc]
        omega
      dsimp only [init]
      omega
    have hcov : target ⊆ final := by
      intro x hx
      have hx_b := Finset.mem_Icc.mp hx
      by_cases hle : x ≤ 12 * (q : ℤ) + 6
      · rcases hinit_cov x (Finset.mem_Icc.mpr ⟨hx_b.1, hle⟩) with hx_init | ⟨r, hr_rem, rfl⟩
        · exact hinit_final hx_init
        · have hr_tgt : r ∈ patchTargetExprs d c :=
            List.mem_append.mpr (Or.inl hr_rem)
          exact hfin_made r (hmatch r hr_tgt)
      · let i : ℕ := (x - (12 * (q : ℤ) + 7)).toNat
        have hi_lt : i < c := by omega
        have hi_mem : (⟨12, 7 + (i : ℤ)⟩ : LinExpr) ∈ patchTargetExprs d c := by
          refine List.mem_append.mpr (Or.inr ?_)
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩
        have hev_x : (⟨12, 7 + (i : ℤ)⟩ : LinExpr).eval q = x := by
          simp only [LinExpr.eval_mk, i]
          omega
        rw [← hev_x]
        exact hfin_made ⟨12, 7 + (i : ℤ)⟩ (hmatch _ hi_mem)
    have hfinal : final = target := runMoves_tight_eq hcard hrun hcov
    rwa [hfinal] at hrun

end Papers.arxiv_2610_10095

end
