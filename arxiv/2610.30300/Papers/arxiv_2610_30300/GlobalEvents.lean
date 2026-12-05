module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.GlobalPiece

/-!
# Breakpoint Events, Tail Selection, and Event-Exclusion Dichotomy

Formalization of the enter/leave breakpoint event tags, affine event values and gradients, tail
event selection, and Lemma `lem_events_flow` from Appendix B.2.2 of Gabriel P. Langlois, Akwum
Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- `EventTag`, `eventValue`, `eventGrad`, `eventValue_sub_eq_inner`.
- `IsPieceEvent`, `exists_tail_event_selection`, `lem_events_flow`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 272–283, `arXiv:2610.30300`):
- Recurring enter/leave event selection and tail extraction: `EventTag`, `eventValue`,
  `eventGrad`, `IsPieceEvent`, `exists_tail_event_selection`.
- `\label{lem:events_flow}`: `lem_events_flow`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private finiteness and recurring-tail helpers -/

private lemma exists_tail_recurring_index {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ᶠ j in atTop, f j = f k := by
  classical
  let nonRec : Set α := {a : α | ¬ ∃ᶠ k in atTop, f k = a}
  have hfin : nonRec.Finite := Set.toFinite nonRec
  have hbd : ∀ a ∈ nonRec, ∃ N : ℕ, ∀ k ≥ N, f k ≠ a := fun a ha ↦ by
    simpa [nonRec, Filter.not_frequently, eventually_atTop] using ha
  choose N hN using fun a : nonRec ↦ hbd a.1 a.2
  let K₀ : ℕ := hfin.toFinset.sup fun a ↦
    if ha : a ∈ nonRec then N ⟨a, ha⟩ else 0
  refine ⟨K₀, fun k hk ↦ ?_⟩
  by_contra hnot
  have hmem : f k ∈ nonRec := hnot
  have hk_ge : N ⟨f k, hmem⟩ ≤ k := by
    have hle := Finset.le_sup (f := fun a ↦ if ha : a ∈ nonRec then N ⟨a, ha⟩ else 0)
      (hfin.mem_toFinset.mpr hmem)
    rw [show (if ha : f k ∈ nonRec then N ⟨f k, ha⟩ else 0) = N ⟨f k, hmem⟩ by simp [hmem]] at hle
    exact hle.trans hk
  exact hN ⟨f k, hmem⟩ k hk_ge rfl

/-! ### Event Tags, Affine Event Values, and `lem_events_flow` -/

/-- Enter or leave event tag at a breakpoint `τ^{(k+1)}`. -/
inductive EventTag (m : ℕ) where
  | enter (i : Fin m)
  | leave (B : Finset (Fin m)) (i : Fin m)
  deriving DecidableEq

private lemma finite_eventTag (m : ℕ) : Finite (EventTag m) := by
  let enc : EventTag m → Fin m ⊕ (Finset (Fin m) × Fin m)
    | .enter i => Sum.inl i
    | .leave B i => Sum.inr (B, i)
  refine Finite.of_injective enc fun a b hab ↦ ?_
  cases a <;> cases b <;>
    simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hab
  · rw [hab]
  · rw [hab.1, hab.2]

section EventDefs
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Event value `φ(x)`: `[A x]_i - b_i` for an enter event, `[p_B(x)]_i` for a leave event. -/
def eventValue (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (ev : EventTag m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match ev with
  | .enter i => (A *ᵥ x.ofLp) i - b i
  | .leave B i => if hi : i ∈ B then lsMultiplier Q A c x B ⟨i, hi⟩ else 0

theorem eventValue_enter (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    eventValue Q A b c (.enter i) x = (A *ᵥ x.ofLp) i - b i := by
  rw [eventValue]

theorem eventValue_leave (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) {B : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ B) (x : EuclideanSpace ℝ (Fin n)) :
    eventValue Q A b c (.leave B i) x = lsMultiplier Q A c x B ⟨i, hi⟩ := by
  simp [eventValue, hi]

/-- Gradient `a ∈ ℝⁿ` of the affine event value `eventValue Q A b c ev`. -/
def eventGrad (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (ev : EventTag m) :
    EuclideanSpace ℝ (Fin n) :=
  match ev with
  | .enter i => rowVec A i
  | .leave B i => if hi : i ∈ B then leaveGrad Q A B ⟨i, hi⟩ else 0

theorem eventGrad_enter (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : eventGrad Q A (.enter i) = rowVec A i := by
  rw [eventGrad]

theorem eventGrad_leave (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {B : Finset (Fin m)} {i : Fin m} (hi : i ∈ B) :
    eventGrad Q A (.leave B i) = leaveGrad Q A B ⟨i, hi⟩ := by
  simp [eventGrad, hi]

theorem eventValue_sub_eq_inner (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (ev : EventTag m)
    (x y : EuclideanSpace ℝ (Fin n)) :
    eventValue Q A b c ev x - eventValue Q A b c ev y = ⟪eventGrad Q A ev, x - y⟫_ℝ := by
  cases ev with
  | enter i =>
    simp only [eventValue, eventGrad, inner_rowVec_left, WithLp.ofLp_sub, Matrix.mulVec_sub,
      Pi.sub_apply]
    ring
  | leave B i =>
    by_cases hi : i ∈ B
    · simp only [eventValue, eventGrad, hi, ↓reduceDIte]
      exact lsMultiplier_sub_eq_inner Q A c x y B ⟨i, hi⟩
    · simp [eventValue, eventGrad, hi]

/-- Predicate asserting that `ev` realizes an enter or leave event of `lem_pieces_flow` `(ii)` at
the `k`-th breakpoint `τ^{(k+1)}`. -/
def IsPieceEvent (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ev : EventTag m) : Prop :=
  let x := slowSolution Q A b c x₀
  let τk := (globalTau Q A b c pSel x₀ k).toReal
  let τNext := globalTau Q A b c pSel x₀ (k + 1)
  let xNext := globalX Q A b c pSel x₀ (k + 1)
  let J := globalJ Q A b c pSel x₀ k
  let R := globalR Q A b c pSel x₀ k
  match ev with
  | .enter i =>
      i ∉ J ∧
      (∀ τ : ℝ, τk < τ → ENNReal.ofReal τ < τNext → (A *ᵥ (x τ).ofLp) i < b i) ∧
      (A *ᵥ xNext.ofLp) i = b i
  | .leave B i =>
      ∃ hiB : i ∈ B, B ⊆ J ∪ R ∧ HasLinearIndependentRows A B ∧
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
        Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R) : Set (Fin m))) ∧
      (∃ τ : ℝ, τk < τ ∧ ENNReal.ofReal τ < τNext ∧
        lsMultiplier Q A c (x τ) B ⟨i, hiB⟩ ≠ 0) ∧
      lsMultiplier Q A c xNext B ⟨i, hiB⟩ = 0

theorem eventValue_eq_zero_of_isPieceEvent {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {k : ℕ} {ev : EventTag m} (hev : IsPieceEvent Q A b c pSel x₀ k ev) :
    eventValue Q A b c ev (globalX Q A b c pSel x₀ (k + 1)) = 0 := by
  cases ev with
  | enter i =>
    dsimp only [IsPieceEvent] at hev
    rw [eventValue_enter, hev.2.2, sub_self]
  | leave B i =>
    obtain ⟨hiB, -, -, -, -, hzero⟩ := hev
    rw [eventValue_leave Q A b c hiB, hzero]

theorem isPieceEvent_leave_mem {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {k : ℕ} {B : Finset (Fin m)} {i : Fin m}
    (hev : IsPieceEvent Q A b c pSel x₀ k (.leave B i)) : i ∈ B :=
  hev.1

theorem exists_tail_event_selection (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) :
    ∃ (K₀ : ℕ) (ev : ℕ → EventTag m),
      (∀ k : ℕ, IsPieceEvent Q A b c pSel x₀ k (ev k)) ∧
      ∀ k ≥ K₀, ∃ᶠ j in atTop,
        globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ k ∧ ev j = ev k := by
  classical
  have hex : ∀ k : ℕ, ∃ e : EventTag m, IsPieceEvent Q A b c pSel x₀ k e := fun k ↦ by
    have h := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).2 (hinf (k + 1))
    rcases h with ⟨i, hiJ, hlt, hnext⟩ | ⟨B, i, hiB, hsub, hli, hspan, hnz, hnext⟩
    · exact ⟨.enter i, hiJ, hlt, hnext⟩
    · exact ⟨.leave B i, hiB, hsub, hli, hspan, hnz, hnext⟩
  choose ev hev using hex
  let : Finite (EventTag m) := finite_eventTag m
  let pair : ℕ → Finset (Fin m) × EventTag m := fun k ↦ (globalJ Q A b c pSel x₀ k, ev k)
  obtain ⟨K₀, hK₀⟩ := exists_tail_recurring_index pair
  refine ⟨K₀, ev, hev, fun k hk ↦ ?_⟩
  exact (hK₀ k hk).mono fun j hj ↦ ⟨congrArg Prod.fst hj, congrArg Prod.snd hj⟩

/-- Event-exclusion lemma: if `x(τ)` has infinitely many breakpoints
and every recurring event value on the tail `[K₀, ∞)` satisfies `φ(x(τ)) = ⟪a, D τ⟫` on an interval
set `U` containing all tail pieces `[τ^{(k)}, τ^{(k+1)}]`, and every recurring gradient `a ∈ Φ`
eventually vanishes identically or has no zero in `U` from some `τ_a ∈ U` onward, then no piece
of the tail starts after `sup_{a ∈ Φ} τ_a`. -/
theorem lem_events_flow (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤)
    {K₀ : ℕ} {ev : ℕ → EventTag m}
    (hev : ∀ k : ℕ, IsPieceEvent Q A b c pSel x₀ k (ev k))
    {D : ℝ → EuclideanSpace ℝ (Fin n)} {U : Set ℝ}
    (hU : ∀ k ≥ K₀, ∀ τ : ℝ, (globalTau Q A b c pSel x₀ k).toReal ≤ τ →
      ENNReal.ofReal τ ≤ globalTau Q A b c pSel x₀ (k + 1) → τ ∈ U)
    (hrepr : ∀ k ≥ K₀, ∀ τ ∈ U,
      eventValue Q A b c (ev k) (slowSolution Q A b c x₀ τ) = ⟪eventGrad Q A (ev k), D τ⟫_ℝ)
    (hdich : ∀ a : EuclideanSpace ℝ (Fin n), (∃ k ≥ K₀, eventGrad Q A (ev k) = a) →
      ∃ τ_a ∈ U,
        (∀ τ ∈ U, τ_a ≤ τ → ⟪a, D τ⟫_ℝ = 0) ∨ (∀ τ ∈ U, τ_a ≤ τ → ⟪a, D τ⟫_ℝ ≠ 0)) :
    ∃ τ' ∈ U, ∀ k ≥ K₀, (globalTau Q A b c pSel x₀ k).toReal ≤ τ' := by
  classical
  have hPhi_fin : {a : EuclideanSpace ℝ (Fin n) | ∃ k ≥ K₀, eventGrad Q A (ev k) = a}.Finite := by
    let : Finite (EventTag m) := finite_eventTag m
    exact ((Set.finite_univ : (Set.univ : Set (EventTag m)).Finite).image (eventGrad Q A)).subset
      (by rintro a ⟨k, _, rfl⟩; exact ⟨ev k, mem_univ _, rfl⟩)
  let Phi : Finset (EuclideanSpace ℝ (Fin n)) := hPhi_fin.toFinset
  have hPhi_mem : ∀ {a}, a ∈ Phi ↔ ∃ k ≥ K₀, eventGrad Q A (ev k) = a := fun {a} ↦ by
    simp [Phi]
  have hPhi_ne : Phi.Nonempty := ⟨eventGrad Q A (ev K₀), hPhi_mem.mpr ⟨K₀, le_rfl, rfl⟩⟩
  have hchoose_tau : ∀ a : EuclideanSpace ℝ (Fin n), ∃ τ_a : ℝ,
      (a ∈ Phi → τ_a ∈ U ∧
        ((∀ τ ∈ U, τ_a ≤ τ → ⟪a, D τ⟫_ℝ = 0) ∨
          (∀ τ ∈ U, τ_a ≤ τ → ⟪a, D τ⟫_ℝ ≠ 0))) := fun a ↦ by
    by_cases ha : a ∈ Phi
    · obtain ⟨τ_a, hτ_U, hτ_alt⟩ := hdich a (hPhi_mem.mp ha)
      exact ⟨τ_a, fun _ ↦ ⟨hτ_U, hτ_alt⟩⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose τ_of hτ_of using hchoose_tau
  obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Phi.exists_mem_eq_sup' hPhi_ne τ_of
  let τ' : ℝ := Phi.sup' hPhi_ne τ_of
  have hτ'_eq : τ' = τ_of aMax := haMax_eq
  have hτ'_mem : τ' ∈ U := hτ'_eq ▸ (hτ_of aMax haMax_mem).1
  refine ⟨τ', hτ'_mem, fun k hk ↦ ?_⟩
  by_contra! hlt_τ'
  have ha_mem : eventGrad Q A (ev k) ∈ Phi := hPhi_mem.mpr ⟨k, hk, rfl⟩
  have hτ_a_le : τ_of (eventGrad Q A (ev k)) ≤ τ' := Finset.le_sup' τ_of ha_mem
  have hτ_a_lt_τk : τ_of (eventGrad Q A (ev k)) <
      (globalTau Q A b c pSel x₀ k).toReal := hτ_a_le.trans_lt hlt_τ'
  have hmono := strictMono_globalTau hQ hx₀ hpSel hinf
  have hk_lt_next : (globalTau Q A b c pSel x₀ k).toReal <
      (globalTau Q A b c pSel x₀ (k + 1)).toReal := hmono (Nat.lt_succ_self k)
  have hnext_U : (globalTau Q A b c pSel x₀ (k + 1)).toReal ∈ U :=
    hU k hk _ hk_lt_next.le (by rw [ENNReal.ofReal_toReal (hinf (k + 1))])
  have hnext_eq_x : globalX Q A b c pSel x₀ (k + 1) =
      slowSolution Q A b c x₀ (globalTau Q A b c pSel x₀ (k + 1)).toReal :=
    (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.1
  have hnext_zero : ⟪eventGrad Q A (ev k), D (globalTau Q A b c pSel x₀ (k + 1)).toReal⟫_ℝ = 0 := by
    rw [← hrepr k hk _ hnext_U, ← hnext_eq_x]
    exact eventValue_eq_zero_of_isPieceEvent (hev k)
  have hnext_ge : τ_of (eventGrad Q A (ev k)) ≤ (globalTau Q A b c pSel x₀ (k + 1)).toReal :=
    (hτ_a_lt_τk.trans hk_lt_next).le
  rcases (hτ_of _ ha_mem).2 with hall_zero | hall_ne
  · cases hevk : ev k with
    | enter i =>
      let τMid : ℝ :=
        ((globalTau Q A b c pSel x₀ k).toReal + (globalTau Q A b c pSel x₀ (k + 1)).toReal) / 2
      have hmid_lo : (globalTau Q A b c pSel x₀ k).toReal < τMid := by dsimp [τMid]; linarith
      have hmid_hi : τMid < (globalTau Q A b c pSel x₀ (k + 1)).toReal := by
        dsimp [τMid]; linarith
      have hmid_lt : ENNReal.ofReal τMid < globalTau Q A b c pSel x₀ (k + 1) :=
        (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hmid_lo.le)
          (hinf (k + 1))).mpr hmid_hi
      have hmid_U : τMid ∈ U := hU k hk τMid hmid_lo.le hmid_lt.le
      have hmid_ge : τ_of (eventGrad Q A (ev k)) ≤ τMid := (hτ_a_lt_τk.trans hmid_lo).le
      have hev_k := hev k
      rw [hevk] at hev_k
      have hval_lt : eventValue Q A b c (ev k) (slowSolution Q A b c x₀ τMid) < 0 := by
        rw [hevk, eventValue_enter, sub_neg]
        exact hev_k.2.1 τMid hmid_lo hmid_lt
      have hzero := hall_zero τMid hmid_U hmid_ge
      rw [← hrepr k hk τMid hmid_U] at hzero
      exact hval_lt.ne hzero
    | leave B i =>
      have hev_k := hev k
      rw [hevk] at hev_k
      obtain ⟨hiB, -, -, -, ⟨τ, hτ1, hτ2, hτ_ne⟩, -⟩ := hev_k
      have hτ_le : ENNReal.ofReal τ ≤ globalTau Q A b c pSel x₀ (k + 1) := hτ2.le
      have hτ_U : τ ∈ U := hU k hk τ hτ1.le hτ_le
      have hτ_ge : τ_of (eventGrad Q A (ev k)) ≤ τ := (hτ_a_lt_τk.trans hτ1).le
      have hval_ne : eventValue Q A b c (ev k) (slowSolution Q A b c x₀ τ) ≠ 0 := by
        rw [hevk, eventValue_leave Q A b c hiB]; exact hτ_ne
      have hzero := hall_zero τ hτ_U hτ_ge
      rw [← hrepr k hk τ hτ_U] at hzero
      exact hval_ne hzero
  · exact hall_ne _ hnext_U hnext_ge hnext_zero

end EventDefs

end Papers.arxiv_2610_30300
