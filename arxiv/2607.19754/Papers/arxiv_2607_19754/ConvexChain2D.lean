module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
public import Papers.arxiv_2607_19754.IntervalSweep1D

/-!
# Segmented Partitions and 2D Piecewise-Linear Envelopes

This module provides the 2D piecewise-linear envelope and linear two-pointer merge primitives
used in Section 5.1 (Theorem 5.1, `O(n³ log n)` slice classifier minimizing `k_R` with `k_B = 0`):

* **`Segmented`, `zipSegmentedT`**: linear two-pointer merge of sorted piecewise-constant
  partitions of `ℝ`.
* **`PLChain`, `buildUpperEnv2DT`, `buildLowerEnv2DT`**: `O(k log k)` amortized monotone-stack
  construction of the upper (convex) and lower (concave) piecewise-linear envelopes of `k` lines
  in `ℝ²`.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Segmented Partitions of `ℝ` and Linear Two-Pointer Merge -/

/-- A partition of `ℝ` into consecutive closed intervals `(-∞, x₁], [x₁, x₂], ..., [x_k, +∞)`,
carrying a payload `α` on each segment. -/
public structure Segmented (α : Type) where
  /-- Payload on the leftmost segment `(-∞, x₁]` (or all of `ℝ` if `rest = []`). -/
  first : α
  /-- Subsequent segments `(x_i, payload_i)` in strictly increasing order of `x_i`. -/
  rest : List (ℝ × α)

/-- Strictly increasing breakpoints invariant for `Segmented α`. -/
@[expose] public def Segmented.Valid {α : Type} (s : Segmented α) : Prop :=
  s.rest.Pairwise (fun a b ↦ a.1 < b.1)

/-- Evaluate the active payload of `s : Segmented α` at `x : ℝ`. -/
@[expose] public noncomputable def Segmented.evalAux {α : Type} : α → List (ℝ × α) → ℝ → α
  | cur, [], _ => cur
  | cur, (x1, a1) :: tl, x => by
    classical exact if x < x1 then cur else evalAux a1 tl x

/-- Evaluate the payload of `s` at `x`. -/
@[expose] public noncomputable def Segmented.eval {α : Type} (s : Segmented α) (x : ℝ) : α :=
  Segmented.evalAux s.first s.rest x

/-- Extract the consecutive closed intervals `(ClosedInterval, payload)` of `s : Segmented α`. -/
@[expose] public def Segmented.toIntervalsAux {α : Type} :
    Option ℝ → α → List (ℝ × α) → List (ClosedInterval × α)
  | lo, cur, [] => [(⟨lo, none⟩, cur)]
  | lo, cur, (x1, a1) :: tl => (⟨lo, some x1⟩, cur) :: toIntervalsAux (some x1) a1 tl

/-- Consecutive closed intervals covering `ℝ` for `s : Segmented α`. -/
@[expose] public def Segmented.toIntervals {α : Type} (s : Segmented α) :
    List (ClosedInterval × α) :=
  Segmented.toIntervalsAux none s.first s.rest

public theorem Segmented.length_toIntervals {α : Type} (s : Segmented α) :
    s.toIntervals.length = s.rest.length + 1 := by
  unfold Segmented.toIntervals
  suffices h : ∀ (lo : Option ℝ) (cur : α) (rs : List (ℝ × α)),
      (Segmented.toIntervalsAux lo cur rs).length = rs.length + 1 from h none s.first s.rest
  intro lo cur rs
  induction rs generalizing lo cur with
  | nil => simp [Segmented.toIntervalsAux]
  | cons p tl ih => simp [Segmented.toIntervalsAux, ih]

private theorem segmented_toIntervalsAux_lo {α : Type} :
    ∀ (ys : List (ℝ × α)) (x0 : ℝ) (c : α),
      ys.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ q ∈ ys, x0 < q.1) →
      ∀ seg ∈ Segmented.toIntervalsAux (some x0) c ys, ∃ a, seg.1.lo = some a ∧ x0 ≤ a := by
  intro ys
  induction ys with
  | nil =>
    intro x0 c _ _ seg hseg
    simp only [Segmented.toIntervalsAux, List.mem_singleton] at hseg
    rw [hseg]; exact ⟨x0, rfl, le_rfl⟩
  | cons q ys' ih =>
    intro x0 c hpw hlt seg hseg
    rcases List.pairwise_cons.mp hpw with ⟨hq, hys'⟩
    simp only [Segmented.toIntervalsAux, List.mem_cons] at hseg
    rcases hseg with rfl | hseg'
    · exact ⟨x0, rfl, le_rfl⟩
    · rcases ih q.1 q.2 hys' hq seg hseg' with ⟨a, ha, hqa⟩
      exact ⟨a, ha, (hlt q List.mem_cons_self).le.trans hqa⟩

/-- Every `x : ℝ` belongs to some interval `(I, a) ∈ s.toIntervals` with `a = s.eval x`, and
all intervals in `s.toIntervals` are nonempty and strictly ordered in `LeLo` (when `s.Valid`). -/
public theorem Segmented.toIntervals_spec {α : Type} (s : Segmented α) (hs : s.Valid) :
    (∀ seg ∈ s.toIntervals, seg.1.nonemptyBool = true) ∧
    s.toIntervals.Pairwise (fun u v ↦ LeLo u.1.lo v.1.lo ∧
      (∀ b, u.1.hi = some b → ∀ a, v.1.lo = some a → b ≤ a)) ∧
    (∀ x : ℝ, ∃ seg ∈ s.toIntervals, seg.1.mem x ∧ seg.2 = s.eval x) := by
  classical
  suffices h : ∀ (rs : List (ℝ × α)) (lo : Option ℝ) (cur : α),
      rs.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ a, lo = some a → ∀ p ∈ rs, a < p.1) →
      (∀ seg ∈ Segmented.toIntervalsAux lo cur rs, seg.1.nonemptyBool = true) ∧
      (Segmented.toIntervalsAux lo cur rs).Pairwise (fun u v ↦ LeLo u.1.lo v.1.lo ∧
        (∀ b, u.1.hi = some b → ∀ a, v.1.lo = some a → b ≤ a)) ∧
      (∀ x : ℝ, (∀ a, lo = some a → a ≤ x) →
        ∃ seg ∈ Segmented.toIntervalsAux lo cur rs,
          seg.1.mem x ∧ seg.2 = Segmented.evalAux cur rs x) by
    have h0 := h s.rest none s.first hs (by simp)
    exact ⟨h0.1, h0.2.1, fun x ↦ h0.2.2 x (by simp)⟩
  intro rs
  induction rs with
  | nil =>
    intro lo cur _ _
    simp only [Segmented.toIntervalsAux, List.mem_singleton, forall_eq, List.pairwise_singleton,
      exists_eq_left, Segmented.evalAux, true_and]
    refine ⟨(ClosedInterval.nonemptyBool_eq_true_iff _).mpr ⟨lo.getD 0, by
        cases lo <;> simp [ClosedInterval.mem_iff]⟩,
      fun x hlo ↦ ⟨⟨hlo, by simp⟩, trivial⟩⟩
  | cons p tl ih =>
    intro lo cur hpw hlo_lt
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, htl_pw⟩
    have hrec := ih (some p.1) p.2 htl_pw (fun a ha q hq ↦ by cases ha; exact hp_lt q hq)
    have hhead_ne : (ClosedInterval.mk lo (some p.1)).nonemptyBool = true :=
      (ClosedInterval.nonemptyBool_eq_true_iff _).mpr
        ⟨p.1, fun a ha ↦ (hlo_lt a ha p List.mem_cons_self).le,
          fun b hb ↦ by cases hb; exact le_rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro seg hseg
      rcases List.mem_cons.mp hseg with rfl | hseg'
      · exact hhead_ne
      · exact hrec.1 seg hseg'
    · rw [Segmented.toIntervalsAux, List.pairwise_cons]
      refine ⟨fun seg hseg ↦ ?_, hrec.2.1⟩
      rcases segmented_toIntervalsAux_lo tl p.1 p.2 htl_pw hp_lt seg hseg with ⟨a, ha, hpa⟩
      refine ⟨?_, fun b hb a' ha' ↦ by cases hb; rw [ha] at ha'; cases ha'; exact hpa⟩
      cases lo with
      | none => exact leLo_none_left _
      | some lo0 =>
        rw [ha, leLo_some_some]
        exact (hlo_lt lo0 rfl p List.mem_cons_self).le.trans hpa
    · intro x hlo
      simp only [Segmented.toIntervalsAux, Segmented.evalAux]
      by_cases hx : x < p.1
      · simp only [hx, ↓reduceIte]
        exact ⟨(⟨lo, some p.1⟩, cur), List.mem_cons_self,
          ⟨hlo, fun b hb ↦ by cases hb; exact hx.le⟩, rfl⟩
      · simp only [hx, ↓reduceIte]
        rcases hrec.2.2 x (fun a ha ↦ by cases ha; exact not_lt.mp hx) with
          ⟨seg, hseg, hmem, hev⟩
        exact ⟨seg, List.mem_cons_of_mem _ hseg, hmem, hev⟩

/-- Half-open evaluation property of `Segmented.toIntervals`: every piece interval has `lo < hi`
and `s.eval x = seg.2` for all `x ∈ [seg.1.lo, seg.1.hi)`. -/
public theorem Segmented.toIntervals_halfOpen {α : Type} (s : Segmented α) (hs : s.Valid) :
    ∀ seg ∈ s.toIntervals,
      (∀ a b, seg.1.lo = some a → seg.1.hi = some b → a < b) ∧
      (∀ x : ℝ, (∀ a, seg.1.lo = some a → a ≤ x) →
        (∀ b, seg.1.hi = some b → x < b) → s.eval x = seg.2) := by
  classical
  unfold Segmented.toIntervals Segmented.eval
  suffices h : ∀ (rs : List (ℝ × α)) (lo : Option ℝ) (cur : α),
      rs.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ a, lo = some a → ∀ p ∈ rs, a < p.1) →
      ∀ seg ∈ Segmented.toIntervalsAux lo cur rs,
        (∀ a b, seg.1.lo = some a → seg.1.hi = some b → a < b) ∧
        (∀ x : ℝ, (∀ a, seg.1.lo = some a → a ≤ x) →
          (∀ b, seg.1.hi = some b → x < b) → Segmented.evalAux cur rs x = seg.2) from
    h s.rest none s.first hs (by simp)
  intro rs
  induction rs with
  | nil =>
    intro lo cur _ _ seg hseg
    simp only [Segmented.toIntervalsAux, List.mem_singleton] at hseg
    rw [hseg]
    exact ⟨(fun _ _ _ hb ↦ by cases hb), fun _ _ _ ↦ rfl⟩
  | cons p tl ih =>
    intro lo cur hpw hlo_lt seg hseg
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, htl_pw⟩
    simp only [Segmented.toIntervalsAux, List.mem_cons] at hseg
    rcases hseg with rfl | hseg'
    · refine ⟨fun a b ha hb ↦ ?_, fun x _ hhi ↦ ?_⟩
      · cases hb; exact hlo_lt a ha p List.mem_cons_self
      · have hlt : x < p.1 := hhi p.1 rfl
        simp [Segmented.evalAux, hlt]
    · have hrec := ih (some p.1) p.2 htl_pw
        (fun a ha q hq ↦ by cases ha; exact hp_lt q hq) seg hseg'
      refine ⟨hrec.1, fun x hlo hhi ↦ ?_⟩
      rcases segmented_toIntervalsAux_lo tl p.1 p.2 htl_pw hp_lt seg hseg' with ⟨a, ha, hpa⟩
      have hge : p.1 ≤ x := hpa.trans (hlo a ha)
      simp only [Segmented.evalAux, not_lt.mpr hge, ↓reduceIte]
      exact hrec.2 x hlo hhi

/-- Every finite upper endpoint `some c` of an interval in `s.toIntervals` is a breakpoint in
`s.rest`. -/
public theorem Segmented.toIntervals_hi_mem_rest {α : Type} (s : Segmented α)
    {seg : ClosedInterval × α} (hseg : seg ∈ s.toIntervals) {c : ℝ} (hc : seg.1.hi = some c) :
    ∃ p ∈ s.rest, p.1 = c := by
  suffices hbp : ∀ (rs : List (ℝ × α)) (lo0 : Option ℝ) (cur : α),
      ∀ s' ∈ Segmented.toIntervalsAux lo0 cur rs, s'.1.hi = some c →
        ∃ p ∈ rs, p.1 = c from hbp s.rest none s.first seg hseg hc
  intro rs; induction rs with
  | nil =>
    intro lo0 cur s' hs' hsc
    simp only [Segmented.toIntervalsAux, List.mem_singleton] at hs'
    rw [hs'] at hsc; cases hsc
  | cons q tl ihq =>
    intro lo0 cur s' hs' hsc
    simp only [Segmented.toIntervalsAux, List.mem_cons] at hs'
    rcases hs' with rfl | hs''
    · cases hsc; exact ⟨q, List.mem_cons_self, rfl⟩
    · rcases ihq (some q.1) q.2 s' hs'' hsc with ⟨p, hp, hpc⟩
      exact ⟨p, List.mem_cons_of_mem q hp, hpc⟩

/-- Adjacent intervals in `s.toIntervals` satisfy `u.1.hi ≤ v.1.lo` via witnessed finite
endpoints. -/
public theorem Segmented.toIntervals_pairwise_hi_le_lo {α : Type} (s : Segmented α) (hs : s.Valid) :
    s.toIntervals.Pairwise (fun u v ↦ ∃ b a : ℝ, u.1.hi = some b ∧ v.1.lo = some a ∧ b ≤ a) := by
  unfold Segmented.toIntervals
  suffices h : ∀ (rs : List (ℝ × α)) (lo0 : Option ℝ) (cur : α),
      rs.Pairwise (fun u v ↦ u.1 < v.1) →
      (Segmented.toIntervalsAux lo0 cur rs).Pairwise
        (fun u v ↦ ∃ b a : ℝ, u.1.hi = some b ∧ v.1.lo = some a ∧ b ≤ a) from
    h s.rest none s.first hs
  intro rs; induction rs with
  | nil => intro _ _ _; simp [Segmented.toIntervalsAux]
  | cons p tl ih =>
    intro lo0 cur hpw
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, htl_pw⟩
    rw [Segmented.toIntervalsAux, List.pairwise_cons]
    refine ⟨fun seg hseg ↦ ?_, ih (some p.1) p.2 htl_pw⟩
    rcases segmented_toIntervalsAux_lo tl p.1 p.2 htl_pw hp_lt seg hseg with ⟨a, ha, hpa⟩
    exact ⟨p.1, a, rfl, ha, hpa⟩

/-- Mapping the payload of a `Segmented` preserves validity. -/
public theorem Segmented.map_valid {α β : Type} (f : α → β) {s : Segmented α} (hs : s.Valid) :
    (Segmented.mk (f s.first) (s.rest.map (fun p ↦ (p.1, f p.2)))).Valid := by
  unfold Segmented.Valid
  rw [List.pairwise_map]
  exact hs

/-- Mapping the payload of a `Segmented` commutes with `Segmented.eval`. -/
public theorem Segmented.map_eval {α β : Type} (f : α → β) (s : Segmented α) (x : ℝ) :
    (Segmented.mk (f s.first) (s.rest.map (fun p ↦ (p.1, f p.2)))).eval x = f (s.eval x) := by
  classical
  unfold Segmented.eval
  dsimp only
  suffices h : ∀ (rs : List (ℝ × α)) (cur : α),
      Segmented.evalAux (f cur) (rs.map (fun p ↦ (p.1, f p.2))) x =
        f (Segmented.evalAux cur rs x) from h s.rest s.first
  intro rs; induction rs with
  | nil => intro cur; rfl
  | cons p tl ih =>
    intro cur; simp only [List.map_cons, Segmented.evalAux]
    split_ifs <;> simp [ih]

/-- Linear two-pointer merge of two `Segmented` breakpoint lists in `O(|xs| + |ys|)` ticks. -/
private noncomputable def zipSegAuxT {α β : Type} :
    α → β → List (ℝ × α) → List (ℝ × β) → TimeM ℕ (List (ℝ × (α × β)))
  | _, _, [], [] => stepT 1 []
  | a, _, [], (y, b') :: ys => do
    TimeM.tick 1
    let tl ← zipSegAuxT a b' [] ys
    pure ((y, (a, b')) :: tl)
  | _, b, (x, a') :: xs, [] => do
    TimeM.tick 1
    let tl ← zipSegAuxT a' b xs []
    pure ((x, (a', b)) :: tl)
  | a, b, (x, a') :: xs, (y, b') :: ys => by
    classical
    exact if x < y then do
      TimeM.tick 1
      let tl ← zipSegAuxT a' b xs ((y, b') :: ys)
      pure ((x, (a', b)) :: tl)
    else if y < x then do
      TimeM.tick 1
      let tl ← zipSegAuxT a b' ((x, a') :: xs) ys
      pure ((y, (a, b')) :: tl)
    else do
      TimeM.tick 1
      let tl ← zipSegAuxT a' b' xs ys
      pure ((x, (a', b')) :: tl)
termination_by _ _ xs ys => xs.length + ys.length

/-- Merge two `Segmented` partitions of `ℝ` into their common refinement in `O(|s| + |t|)` ticks. -/
public noncomputable def zipSegmentedT {α β : Type} (s : Segmented α) (t : Segmented β) :
    TimeM ℕ (Segmented (α × β)) := do
  let rs ← zipSegAuxT s.first t.first s.rest t.rest
  pure ⟨(s.first, t.first), rs⟩

private theorem zipSegAuxT_spec {α β : Type} :
    ∀ (xs : List (ℝ × α)) (ys : List (ℝ × β)) (a : α) (b : β),
      xs.Pairwise (fun u v ↦ u.1 < v.1) →
      ys.Pairwise (fun u v ↦ u.1 < v.1) →
      let res := (zipSegAuxT a b xs ys).ret
      res.length ≤ xs.length + ys.length ∧
      (zipSegAuxT a b xs ys).time ≤ 2 * (xs.length + ys.length) + 1 ∧
      res.Pairwise (fun u v ↦ u.1 < v.1) ∧
      (∀ z : ℝ, (∀ u ∈ xs, z < u.1) → (∀ v ∈ ys, z < v.1) → ∀ w ∈ res, z < w.1) ∧
      (∀ x : ℝ, Segmented.evalAux (a, b) res x =
        (Segmented.evalAux a xs x, Segmented.evalAux b ys x)) := by
  classical
  intro xs ys
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | ind m ih =>
    intro a b hxs hys
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp [zipSegAuxT, Segmented.evalAux]
      | cons p ys =>
        rcases p with ⟨y, b'⟩
        rcases List.pairwise_cons.mp hys with ⟨hy_lt, hys_pw⟩
        have hrec := ih ys.length (by simp at hn; omega) [] ys (by simp) a b' List.Pairwise.nil
          hys_pw
        rw [zipSegAuxT]
        simp only [List.length_nil, List.length_cons, zero_add] at hn
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨hrec.2.2.2.1 y (by simp) hy_lt, hrec.2.2.1⟩
        · intro z _ hzy w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hzy (y, b') List.mem_cons_self
          · exact hrec.2.2.2.1 z (by simp) (fun v hv ↦ hzy v (List.mem_cons_of_mem _ hv)) w hw'
        · intro x; simp only [Segmented.evalAux]
          by_cases hlt : x < y
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]; exact hrec.2.2.2.2 x
    | cons p xs =>
      rcases p with ⟨x1, a'⟩
      rcases List.pairwise_cons.mp hxs with ⟨hx_lt, hxs_pw⟩
      cases ys with
      | nil =>
        have hrec := ih xs.length (by simp at hn; omega) xs [] (by simp) a' b hxs_pw
          List.Pairwise.nil
        rw [zipSegAuxT]
        simp only [List.length_nil, List.length_cons, add_zero] at hn
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨hrec.2.2.2.1 x1 hx_lt (by simp), hrec.2.2.1⟩
        · intro z hzx _ w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hzx (x1, a') List.mem_cons_self
          · exact hrec.2.2.2.1 z (fun u hu ↦ hzx u (List.mem_cons_of_mem _ hu)) (by simp) w hw'
        · intro x; simp only [Segmented.evalAux]
          by_cases hlt : x < x1
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]; exact hrec.2.2.2.2 x
      | cons q ys =>
        rcases q with ⟨y1, b'⟩
        rcases List.pairwise_cons.mp hys with ⟨hy_lt, hys_pw⟩
        rw [zipSegAuxT]
        simp only [List.length_cons] at hn
        split_ifs with hxy hyx
        · have hrec := ih (xs.length + (ys.length + 1)) (by omega)
            xs ((y1, b') :: ys) (by simp) a' b hxs_pw hys
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨hrec.2.2.2.1 x1 hx_lt (fun v hv ↦ ?_), hrec.2.2.1⟩
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hxy
            · exact hxy.trans (hy_lt v hv')
          · intro z hzx hzy w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hzx (x1, a') List.mem_cons_self
            · exact hrec.2.2.2.1 z (fun u hu ↦ hzx u (List.mem_cons_of_mem _ hu)) hzy w hw'
          · intro x; simp only [Segmented.evalAux]
            by_cases h1 : x < x1
            · have h2 : x < y1 := h1.trans hxy
              simp [h1, h2]
            · simp only [h1, ↓reduceIte]; exact hrec.2.2.2.2 x
        · have hrec := ih ((xs.length + 1) + ys.length) (by omega)
            ((x1, a') :: xs) ys (by simp) a b' hxs hys_pw
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨hrec.2.2.2.1 y1 (fun u hu ↦ ?_) hy_lt, hrec.2.2.1⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hyx
            · exact hyx.trans (hx_lt u hu')
          · intro z hzx hzy w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hzy (y1, b') List.mem_cons_self
            · exact hrec.2.2.2.1 z hzx (fun v hv ↦ hzy v (List.mem_cons_of_mem _ hv)) w hw'
          · intro x; simp only [Segmented.evalAux]
            by_cases h1 : x < y1
            · have h2 : x < x1 := h1.trans hyx
              simp [h1, h2]
            · simp only [h1, ↓reduceIte]; exact hrec.2.2.2.2 x
        · have heq : x1 = y1 := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
          subst heq
          have hrec := ih (xs.length + ys.length) (by omega)
            xs ys rfl a' b' hxs_pw hys_pw
          simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨hrec.2.2.2.1 x1 hx_lt hy_lt, hrec.2.2.1⟩
          · intro z hzx hzy w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hzx (x1, a') List.mem_cons_self
            · exact hrec.2.2.2.1 z (fun u hu ↦ hzx u (List.mem_cons_of_mem _ hu))
                (fun v hv ↦ hzy v (List.mem_cons_of_mem _ hv)) w hw'
          · intro x; simp only [Segmented.evalAux]
            by_cases h1 : x < x1
            · simp [h1]
            · simp only [h1, ↓reduceIte]; exact hrec.2.2.2.2 x

public theorem zipSegmentedT_spec {α β : Type} (s : Segmented α) (t : Segmented β)
    (hs : s.Valid) (ht : t.Valid) :
    let res := (zipSegmentedT s t).ret
    res.Valid ∧
    res.rest.length ≤ s.rest.length + t.rest.length ∧
    (zipSegmentedT s t).time ≤ 2 * (s.rest.length + t.rest.length) + 1 ∧
    ∀ x : ℝ, res.eval x = (s.eval x, t.eval x) := by
  have h := zipSegAuxT_spec s.rest t.rest s.first t.first hs ht
  unfold zipSegmentedT Segmented.Valid Segmented.eval
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

/-! ## 2D Piecewise-Linear Envelopes (`buildUpperEnv2DT` / `buildLowerEnv2DT`) -/

/-- A piecewise-linear function `ℝ → ℝ` stored as a `Segmented (ℝ × ℝ)` of affine lines `(m, c)`. -/
public abbrev PLChain : Type := Segmented (ℝ × ℝ)

/-- Evaluate a `PLChain` at `x : ℝ`. -/
@[expose] public noncomputable def PLChain.evalAt (ch : PLChain) (x : ℝ) : ℝ :=
  let mc := ch.eval x
  mc.1 * x + mc.2

/-- Negate every affine piece `(m, c) ↦ (-m, -c)` of a `PLChain`. -/
public def PLChain.neg (ch : PLChain) : PLChain :=
  ⟨(-ch.first.1, -ch.first.2), ch.rest.map (fun p ↦ (p.1, (-p.2.1, -p.2.2)))⟩

/-- A `PLChain` is continuous at every breakpoint if adjacent affine pieces agree there. -/
@[expose] public def PLChain.ContinuousAux : (ℝ × ℝ) → List (ℝ × (ℝ × ℝ)) → Prop
  | _, [] => True
  | mc, (x1, mc1) :: tl =>
    mc.1 * x1 + mc.2 = mc1.1 * x1 + mc1.2 ∧ ContinuousAux mc1 tl

/-- Well-formedness + continuity of a `PLChain`. -/
@[expose] public def PLChain.ContinuousValid (ch : PLChain) : Prop :=
  ch.Valid ∧ PLChain.ContinuousAux ch.first ch.rest

/-- Evaluation of a `PLChain` at `x` equals the affine piece `ch.eval x` applied to `x`. -/
public theorem PLChain.evalAt_eq (ch : PLChain) (x : ℝ) :
    ch.evalAt x = (ch.eval x).1 * x + (ch.eval x).2 := rfl

public theorem PLChain.neg_evalAt (ch : PLChain) (x : ℝ) :
    ch.neg.evalAt x = -ch.evalAt x := by
  classical
  unfold PLChain.evalAt PLChain.neg Segmented.eval
  suffices h : ∀ (rs : List (ℝ × (ℝ × ℝ))) (cur : ℝ × ℝ),
      Segmented.evalAux (-cur.1, -cur.2) (rs.map (fun p ↦ (p.1, (-p.2.1, -p.2.2)))) x =
        (-(Segmented.evalAux cur rs x).1, -(Segmented.evalAux cur rs x).2) by
    rw [h ch.rest ch.first]; dsimp only; ring
  intro rs
  induction rs with
  | nil => intro cur; rfl
  | cons p tl ih =>
    intro cur
    simp only [List.map_cons, Segmented.evalAux]
    split_ifs with hlt
    · rfl
    · exact ih p.2

public theorem PLChain.neg_continuousValid {ch : PLChain} (h : ch.ContinuousValid) :
    ch.neg.ContinuousValid := by
  rcases h with ⟨hval, hcont⟩
  refine ⟨?_, ?_⟩
  · unfold Segmented.Valid PLChain.neg
    rw [List.pairwise_map]
    exact hval
  · unfold PLChain.neg
    dsimp only
    suffices h2 : ∀ (rs : List (ℝ × (ℝ × ℝ))) (cur : ℝ × ℝ),
        PLChain.ContinuousAux cur rs →
        PLChain.ContinuousAux (-cur.1, -cur.2)
          (rs.map (fun p ↦ (p.1, (-p.2.1, -p.2.2)))) from h2 ch.rest ch.first hcont
    intro rs
    induction rs with
    | nil => intro _ _; trivial
    | cons p tl ih =>
      intro cur ⟨h1, h2⟩
      exact ⟨by linarith, ih p.2 h2⟩

/-- On every closed interval `(I, mc)` of a continuous valid `PLChain`, `mc.1 * x + mc.2` agrees
with `ch.evalAt x` at EVERY `x ∈ I` (including the right endpoint `x = I.hi`). -/
public theorem PLChain.evalAt_eq_on_interval {ch : PLChain} (hch : ch.ContinuousValid)
    {seg : ClosedInterval × (ℝ × ℝ)} (hseg : seg ∈ ch.toIntervals)
    {x : ℝ} (hx : seg.1.mem x) :
    ch.evalAt x = seg.2.1 * x + seg.2.2 := by
  classical
  unfold PLChain.evalAt Segmented.eval
  rcases hch with ⟨hval, hcont⟩
  suffices h : ∀ (rs : List (ℝ × (ℝ × ℝ))) (lo : Option ℝ) (cur : ℝ × ℝ),
      rs.Pairwise (fun a b ↦ a.1 < b.1) →
      PLChain.ContinuousAux cur rs →
      (∀ a, lo = some a → ∀ p ∈ rs, a < p.1) →
      ∀ seg ∈ Segmented.toIntervalsAux lo cur rs,
        ∀ x : ℝ, seg.1.mem x →
          let mc := Segmented.evalAux cur rs x
          mc.1 * x + mc.2 = seg.2.1 * x + seg.2.2 from
    h ch.rest none ch.first hval hcont (by simp) seg hseg x hx
  intro rs
  induction rs with
  | nil =>
    intro lo cur _ _ _ seg hseg x _
    simp only [Segmented.toIntervalsAux, List.mem_singleton] at hseg; rw [hseg]; rfl
  | cons p tl ih =>
    intro lo cur hpw hcont hlo_lt seg hseg x hx
    rcases List.pairwise_cons.mp hpw with ⟨hp_lt, htl_pw⟩
    rcases hcont with ⟨hagree, hcont_tl⟩
    simp only [Segmented.toIntervalsAux, List.mem_cons] at hseg
    rcases hseg with rfl | hseg'
    · simp only [Segmented.evalAux]
      by_cases hlt : x < p.1
      · simp [hlt]
      · have hle : x ≤ p.1 := hx.2 p.1 rfl
        have hxp : x = p.1 := le_antisymm hle (not_lt.mp hlt)
        subst hxp
        simp only [lt_self_iff_false, ↓reduceIte]
        have hev_p : Segmented.evalAux p.2 tl p.1 = p.2 := by
          cases tl with
          | nil => rfl
          | cons q tl' =>
            simp only [Segmented.evalAux]
            have hlt_q : p.1 < q.1 := hp_lt q List.mem_cons_self
            simp [hlt_q]
        rw [hev_p]; exact hagree.symm
    · rcases segmented_toIntervalsAux_lo tl p.1 p.2 htl_pw hp_lt seg hseg' with ⟨a, ha, hpa⟩
      have hlo_ge : p.1 ≤ x := hpa.trans (hx.1 a ha)
      simp only [Segmented.evalAux, not_lt.mpr hlo_ge, ↓reduceIte]
      exact ih (some p.1) p.2 htl_pw hcont_tl
        (fun a ha q hq ↦ by cases ha; exact hp_lt q hq) seg hseg' x hx

/-- Monotone-stack pop loop for upper-envelope construction. -/
private noncomputable def envPopT (m c : ℝ) :
    List (Option ℝ × ℝ × ℝ) → TimeM ℕ (List (Option ℝ × ℝ × ℝ))
  | [] => stepT 1 []
  | (xPrev, mPrev, cPrev) :: rest => by
    classical
    exact if mPrev = m then do
      TimeM.tick 1
      envPopT m c rest
    else
      let xInt := (cPrev - c) / (m - mPrev)
      match xPrev with
      | some x0 =>
        if xInt ≤ x0 then do
          TimeM.tick 1
          envPopT m c rest
        else stepT 1 ((xPrev, mPrev, cPrev) :: rest)
      | none => stepT 1 ((xPrev, mPrev, cPrev) :: rest)

private theorem envPopT_len_and_time (m c : ℝ) (stk : List (Option ℝ × ℝ × ℝ)) :
    let stk' := (envPopT m c stk).ret
    stk'.length ≤ stk.length ∧
    (envPopT m c stk).time + stk'.length ≤ stk.length + 1 := by
  classical
  induction stk with
  | nil => simp [envPopT]
  | cons hd rest ih =>
    rcases hd with ⟨xPrev, mPrev, cPrev⟩
    rw [envPopT]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      omega
    · cases xPrev with
      | none => simp; omega
      | some x0 =>
        dsimp only
        split_ifs
        · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
          omega
        · simp; omega

/-- Single amortized push step onto the upper-envelope monotone stack. -/
private noncomputable def envPushStepT (stk : List (Option ℝ × ℝ × ℝ)) (mc : ℝ × ℝ) :
    TimeM ℕ (List (Option ℝ × ℝ × ℝ)) := do
  let popped ← envPopT mc.1 mc.2 stk
  TimeM.tick 1
  match popped with
  | [] => pure [(none, mc.1, mc.2)]
  | (_, mPrev, cPrev) :: _ =>
    pure ((some ((cPrev - mc.2) / (mc.1 - mPrev)), mc.1, mc.2) :: popped)

private theorem envPushStepT_len_and_time (stk : List (Option ℝ × ℝ × ℝ)) (mc : ℝ × ℝ) :
    let res := (envPushStepT stk mc).ret
    res.length ≤ stk.length + 1 ∧
    (envPushStepT stk mc).time + res.length ≤ stk.length + 3 := by
  unfold envPushStepT
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  have hpop := envPopT_len_and_time mc.1 mc.2 stk
  cases h : (envPopT mc.1 mc.2 stk).ret with
  | nil =>
    simp only [h, TimeM.ret_pure, TimeM.time_pure, List.length_singleton, List.length_nil] at hpop ⊢
    omega
  | cons hd tl =>
    simp only [h, TimeM.ret_pure, TimeM.time_pure, List.length_cons] at hpop ⊢
    omega

/-- Amortized `O(k)` stack-construction loop over slope-sorted lines. -/
private noncomputable def envPushLoopT :
    List (Option ℝ × ℝ × ℝ) → List (ℝ ×ₗ ℝ) → TimeM ℕ (List (Option ℝ × ℝ × ℝ))
  | stk, [] => stepT 1 stk
  | stk, x :: xs => do
    TimeM.tick 1
    let stk' ← envPushStepT stk (ofLex x)
    envPushLoopT stk' xs

private theorem envPushLoopT_len_and_time (stk : List (Option ℝ × ℝ × ℝ)) (xs : List (ℝ ×ₗ ℝ)) :
    let res := (envPushLoopT stk xs).ret
    res.length ≤ stk.length + xs.length ∧
    (envPushLoopT stk xs).time + res.length ≤ stk.length + 4 * xs.length + 1 := by
  induction xs generalizing stk with
  | nil => simp [envPushLoopT]; omega
  | cons x xs ih =>
    simp only [envPushLoopT, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
      List.length_cons]
    have hstep := envPushStepT_len_and_time stk (ofLex x)
    have hrec := ih (envPushStepT stk (ofLex x)).ret
    omega

/-- Reconstruct a `PLChain` from a bottom-first reversed monotone stack. -/
private def stackToChainAux (fallback : ℝ × ℝ) : List (Option ℝ × ℝ × ℝ) → PLChain
  | [] => ⟨fallback, []⟩
  | (_, m0, c0) :: tl =>
    ⟨(m0, c0), tl.map (fun e ↦ (e.1.getD 0, (e.2.1, e.2.2)))⟩

private def stackToChain (fallback : ℝ × ℝ) (stk : List (Option ℝ × ℝ × ℝ)) : PLChain :=
  stackToChainAux fallback stk.reverse

/-- Stack invariant for the upper-envelope monotone stack (stored top-first). -/
private def StackValid : List (Option ℝ × ℝ × ℝ) → Prop
  | [] => True
  | [(x0, _, _)] => x0 = none
  | (some x1, m1, c1) :: (x2, m2, c2) :: rest =>
    m2 < m1 ∧
    x1 = (c2 - c1) / (m1 - m2) ∧
    (∀ x0, x2 = some x0 → x0 < x1) ∧
    StackValid ((x2, m2, c2) :: rest)
  | (none, _, _) :: _ :: _ => False

private theorem stackValid_push {stk : List (Option ℝ × ℝ × ℝ)} {m c : ℝ}
    (hstk : StackValid stk)
    (hsorted : ∀ e ∈ stk, e.2.1 < m ∨ (e.2.1 = m ∧ e.2.2 ≤ c)) :
    let res := (envPushStepT stk (m, c)).ret
    StackValid res ∧
    res ≠ [] ∧
    (∀ e ∈ res, e.2 = (m, c) ∨ e ∈ stk) ∧
    (∃ e ∈ res, e.2 = (m, c)) ∧
    (∀ e ∈ stk, ∀ x : ℝ, ∃ e' ∈ res, e.2.1 * x + e.2.2 ≤ e'.2.1 * x + e'.2.2) := by
  classical
  suffices h :
      let popped := (envPopT m c stk).ret
      let pushed := match popped with
        | [] => [(none, m, c)]
        | (_, mPrev, cPrev) :: _ => (some ((cPrev - c) / (m - mPrev)), m, c) :: popped
      StackValid pushed ∧
      pushed ≠ [] ∧
      (∀ e ∈ popped, e ∈ stk) ∧
      (∃ e ∈ pushed, e.2 = (m, c)) ∧
      (∀ e ∈ stk, ∀ x : ℝ, ∃ e' ∈ pushed, e.2.1 * x + e.2.2 ≤ e'.2.1 * x + e'.2.2) by
    have hret : (envPushStepT stk (m, c)).ret =
        match (envPopT m c stk).ret with
        | [] => [(none, m, c)]
        | (_, mPrev, cPrev) :: _ =>
          (some ((cPrev - c) / (m - mPrev)), m, c) :: (envPopT m c stk).ret := by
      unfold envPushStepT
      simp only [TimeM.ret_bind]
      cases (envPopT m c stk).ret <;> rfl
    rw [hret]
    refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
    intro e he
    cases hp : (envPopT m c stk).ret with
    | nil =>
      rw [hp] at he; simp only [List.mem_singleton] at he; subst he; exact Or.inl rfl
    | cons hd tl =>
      rw [hp] at he; simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact Or.inl rfl
      · exact Or.inr (h.2.2.1 e (hp ▸ List.mem_cons.mpr he'))
  induction stk with
  | nil =>
    simp [envPopT, StackValid]
  | cons hd rest ih =>
    rcases hd with ⟨xPrev, mPrev, cPrev⟩
    have hhd : mPrev < m ∨ (mPrev = m ∧ cPrev ≤ c) :=
      hsorted (xPrev, mPrev, cPrev) List.mem_cons_self
    have hrest_s : ∀ e ∈ rest, e.2.1 < m ∨ (e.2.1 = m ∧ e.2.2 ≤ c) :=
      fun e he ↦ hsorted e (List.mem_cons_of_mem _ he)
    have hrest_v : StackValid rest := by
      cases rest with
      | nil => trivial
      | cons hd2 tl =>
        rcases hd2 with ⟨x2, m2, c2⟩
        cases xPrev with
        | none => exact False.elim hstk
        | some x1 => exact hstk.2.2.2
    rw [envPopT]
    by_cases hmeq : mPrev = m
    · simp only [hmeq, ↓reduceIte, TimeM.ret_bind]
      have hc_le : cPrev ≤ c := hhd.elim (fun hlt ↦ absurd hmeq (ne_of_lt hlt)) And.right
      have hrec := ih hrest_v hrest_s
      refine ⟨hrec.1, hrec.2.1, fun e he ↦ List.mem_cons_of_mem _ (hrec.2.2.1 e he),
        hrec.2.2.2.1, ?_⟩
      intro e he x
      rcases List.mem_cons.mp he with rfl | he'
      · rcases hrec.2.2.2.1 with ⟨e', he', he'2⟩
        refine ⟨e', he', ?_⟩
        rw [show e'.2.1 = m from congr_arg Prod.fst he'2,
            show e'.2.2 = c from congr_arg Prod.snd he'2]
        linarith
      · exact hrec.2.2.2.2 e he' x
    · have hmlt : mPrev < m := hhd.resolve_right (fun h ↦ hmeq h.1)
      simp only [hmeq, ↓reduceIte]
      cases xPrev with
      | none =>
        have hrest_nil : rest = [] := by
          cases rest with | nil => rfl | cons _ _ => exact False.elim hstk
        subst hrest_nil
        simp only [ret_stepT]
        refine ⟨⟨hmlt, rfl, (fun _ h ↦ by cases h), rfl⟩, List.cons_ne_nil _ _,
          fun _ h ↦ h, ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
        intro e he x; simp only [List.mem_singleton] at he; subst he
        exact ⟨(none, mPrev, cPrev), by simp, le_rfl⟩
      | some x0 =>
        dsimp only
        by_cases hpop : (cPrev - c) / (m - mPrev) ≤ x0
        · simp only [hpop, ↓reduceIte, TimeM.ret_bind]
          have hrec := ih hrest_v hrest_s
          cases rest with
          | nil => exact False.elim (by cases hstk)
          | cons hd2 tl =>
            rcases hd2 with ⟨x2, m2, c2⟩
            rcases hstk with ⟨hm2_lt, hx0_eq, _, _⟩
            have hdom : ∀ x : ℝ,
                mPrev * x + cPrev ≤ m2 * x + c2 ∨ mPrev * x + cPrev ≤ m * x + c := by
              intro x
              by_cases hxx0 : x ≤ x0
              · left
                have hpos : 0 < mPrev - m2 := sub_pos.mpr hm2_lt
                have h1 : (mPrev - m2) * x ≤ (mPrev - m2) * x0 :=
                  mul_le_mul_of_nonneg_left hxx0 hpos.le
                have h2 : (mPrev - m2) * x0 = c2 - cPrev := by
                  rw [hx0_eq]; field_simp [hpos.ne']
                linarith
              · right
                have hpos : 0 < m - mPrev := sub_pos.mpr hmlt
                have hge : (cPrev - c) / (m - mPrev) ≤ x := hpop.trans (le_of_not_ge hxx0)
                have h1 : (m - mPrev) * ((cPrev - c) / (m - mPrev)) ≤ (m - mPrev) * x :=
                  mul_le_mul_of_nonneg_left hge hpos.le
                have h2 : (m - mPrev) * ((cPrev - c) / (m - mPrev)) = cPrev - c := by
                  field_simp [hpos.ne']
                linarith
            refine ⟨hrec.1, hrec.2.1, fun e he ↦ List.mem_cons_of_mem _ (hrec.2.2.1 e he),
              hrec.2.2.2.1, ?_⟩
            intro e he x
            rcases List.mem_cons.mp he with rfl | he'
            · rcases hdom x with hle2 | hlem
              · rcases hrec.2.2.2.2 (x2, m2, c2) List.mem_cons_self x with ⟨e', he', hle'⟩
                exact ⟨e', he', hle2.trans hle'⟩
              · rcases hrec.2.2.2.1 with ⟨e', he', he'2⟩
                refine ⟨e', he', ?_⟩
                rw [show e'.2.1 = m from congr_arg Prod.fst he'2,
                    show e'.2.2 = c from congr_arg Prod.snd he'2]
                exact hlem
            · exact hrec.2.2.2.2 e he' x
        · simp only [hpop, ↓reduceIte, ret_stepT]
          have hgt : x0 < (cPrev - c) / (m - mPrev) := not_le.mp hpop
          refine ⟨⟨hmlt, rfl, fun x0' h ↦ by cases h; exact hgt, hstk⟩, List.cons_ne_nil _ _,
            fun _ h ↦ h, ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
          intro e he x; exact ⟨e, List.mem_cons_of_mem _ he, le_rfl⟩

private theorem envPushLoopT_spec (xs : List (ℝ ×ₗ ℝ)) (stk : List (Option ℝ × ℝ × ℝ))
    (hstk : StackValid stk)
    (hpw : xs.Pairwise (· ≤ ·))
    (hord : ∀ e ∈ stk, ∀ y ∈ xs,
      e.2.1 < (ofLex y).1 ∨ (e.2.1 = (ofLex y).1 ∧ e.2.2 ≤ (ofLex y).2)) :
    let res := (envPushLoopT stk xs).ret
    StackValid res ∧
    (xs ≠ [] → res ≠ []) ∧
    (∀ e ∈ res, e ∈ stk ∨ toLex e.2 ∈ xs) ∧
    (∀ e ∈ stk, ∀ x : ℝ, ∃ e' ∈ res, e.2.1 * x + e.2.2 ≤ e'.2.1 * x + e'.2.2) ∧
    (∀ y ∈ xs, ∀ x : ℝ, ∃ e' ∈ res, (ofLex y).1 * x + (ofLex y).2 ≤ e'.2.1 * x + e'.2.2) := by
  induction xs generalizing stk with
  | nil =>
    simp only [envPushLoopT, ret_stepT, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      List.not_mem_nil, or_false, implies_true, true_and]
    exact ⟨hstk, fun _ h ↦ h, fun e he _ ↦ ⟨e, he, le_rfl⟩, trivial⟩
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hy_le, hys_pw⟩
    have hstep := stackValid_push (m := (ofLex y).1) (c := (ofLex y).2) hstk
      (fun e he ↦ hord e he y List.mem_cons_self)
    set stk' := (envPushStepT stk (ofLex y)).ret
    have hord' : ∀ e ∈ stk', ∀ z ∈ ys,
        e.2.1 < (ofLex z).1 ∨ (e.2.1 = (ofLex z).1 ∧ e.2.2 ≤ (ofLex z).2) := by
      intro e he z hz
      rcases hstep.2.2.1 e he with he_eq | he_stk
      · rw [he_eq]
        have hle := hy_le z hz
        rcases Prod.Lex.le_iff.mp hle with hlt | ⟨h1, h2⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨h1, h2⟩
      · exact hord e he_stk z (List.mem_cons_of_mem y hz)
    have hrec := ih stk' hstep.1 hys_pw hord'
    have hret_eq : (envPushLoopT stk (y :: ys)).ret = (envPushLoopT stk' ys).ret := by
      simp [envPushLoopT, stk']
    rw [hret_eq]
    refine ⟨hrec.1, ?_, ?_, ?_, ?_⟩
    · intro _
      cases ys with
      | nil => simp only [envPushLoopT, ret_stepT]; exact hstep.2.1
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · intro e he
      rcases hrec.2.2.1 e he with he_stk' | he_ys
      · rcases hstep.2.2.1 e he_stk' with he_eq | he_stk
        · right; rw [show toLex e.2 = y from he_eq]; exact List.mem_cons_self
        · exact Or.inl he_stk
      · exact Or.inr (List.mem_cons_of_mem y he_ys)
    · intro e he x
      rcases hstep.2.2.2.2 e he x with ⟨e1, he1, hle1⟩
      rcases hrec.2.2.2.1 e1 he1 x with ⟨e2, he2, hle2⟩
      exact ⟨e2, he2, hle1.trans hle2⟩
    · intro z hz x
      rcases List.mem_cons.mp hz with rfl | hz'
      · rcases hstep.2.2.2.1 with ⟨e1, he1, he1_eq⟩
        rcases hrec.2.2.2.1 e1 he1 x with ⟨e2, he2, hle2⟩
        refine ⟨e2, he2, ?_⟩
        rw [show e1.2.1 = (ofLex z).1 from congr_arg Prod.fst he1_eq,
            show e1.2.2 = (ofLex z).2 from congr_arg Prod.snd he1_eq] at hle2
        exact hle2
      · exact hrec.2.2.2.2 z hz' x

/-- Bottom-first invariant corresponding to `StackValid stk.reverse`. -/
private def RevValidAux : Option ℝ → ℝ → ℝ → List (Option ℝ × ℝ × ℝ) → Prop
  | _, _, _, [] => True
  | xPrev, mPrev, cPrev, (xCur, mCur, cCur) :: tl =>
    ∃ x1 : ℝ, xCur = some x1 ∧
      mPrev < mCur ∧
      x1 = (cPrev - cCur) / (mCur - mPrev) ∧
      (∀ x0, xPrev = some x0 → x0 < x1) ∧
      RevValidAux (some x1) mCur cCur tl

private theorem revValidAux_append_singleton :
    ∀ (rs : List (Option ℝ × ℝ × ℝ)) (xPrev : Option ℝ) (mPrev cPrev x1 m1 c1 : ℝ),
      RevValidAux xPrev mPrev cPrev rs →
      (let last := rs.getLastD (xPrev, mPrev, cPrev)
       last.2.1 < m1 ∧ x1 = (last.2.2 - c1) / (m1 - last.2.1) ∧
       ∀ x0, last.1 = some x0 → x0 < x1) →
      RevValidAux xPrev mPrev cPrev (rs ++ [(some x1, m1, c1)]) := by
  intro rs
  induction rs with
  | nil =>
    intro xPrev mPrev cPrev x1 m1 c1 _ hlast
    exact ⟨x1, rfl, hlast.1, hlast.2.1, hlast.2.2, trivial⟩
  | cons hd tl ih =>
    intro xPrev mPrev cPrev x1 m1 c1 hr hlast
    rcases hd with ⟨xCur, mCur, cCur⟩
    rcases hr with ⟨x2, hx2, hm, hx2_eq, hlt_prev, htl⟩
    subst hx2
    refine ⟨x2, rfl, hm, hx2_eq, hlt_prev, ?_⟩
    have hgl : ((some x2, mCur, cCur) :: tl).getLastD (xPrev, mPrev, cPrev) =
        tl.getLastD (some x2, mCur, cCur) := by
      cases tl <;> simp [List.getLastD]
    rw [hgl] at hlast
    exact ih (some x2) mCur cCur x1 m1 c1 htl hlast

private theorem stackValid_rev :
    ∀ (stk : List (Option ℝ × ℝ × ℝ)), StackValid stk → (hne : stk ≠ []) →
      ∃ m0 c0 tl, stk.reverse = (none, m0, c0) :: tl ∧
        RevValidAux none m0 c0 tl ∧
        tl.getLastD (none, m0, c0) = stk.head hne := by
  intro stk
  induction stk with
  | nil => intro _ hne; exact absurd rfl hne
  | cons hd rest ih =>
    intro hstk _
    rcases hd with ⟨x1, m1, c1⟩
    cases rest with
    | nil =>
      have hx1 : x1 = none := hstk
      subst hx1
      exact ⟨m1, c1, [], by simp, trivial, rfl⟩
    | cons hd2 tl =>
      rcases hd2 with ⟨x2, m2, c2⟩
      cases x1 with
      | none => exact False.elim hstk
      | some x1v =>
        rcases hstk with ⟨hm2, hx1_eq, hlt2, hrest_v⟩
        rcases ih hrest_v (List.cons_ne_nil _ _) with ⟨m0, c0, rtl, hrev, hrv, hlast⟩
        refine ⟨m0, c0, rtl ++ [(some x1v, m1, c1)], ?_, ?_, ?_⟩
        · simp [hrev]
        · apply revValidAux_append_singleton rtl none m0 c0 x1v m1 c1 hrv
          rw [hlast]; exact ⟨hm2, hx1_eq, hlt2⟩
        · simp [List.getLastD_eq_getLast?]

private theorem revValidAux_chain_props :
    ∀ (tl : List (Option ℝ × ℝ × ℝ)) (xPrev : Option ℝ) (mPrev cPrev : ℝ),
      RevValidAux xPrev mPrev cPrev tl →
      let pairs := tl.map (fun e ↦ (e.1.getD 0, (e.2.1, e.2.2)))
      pairs.Pairwise (fun a b ↦ a.1 < b.1) ∧
      (∀ x0, xPrev = some x0 → ∀ p ∈ pairs, x0 < p.1) ∧
      PLChain.ContinuousAux (mPrev, cPrev) pairs ∧
      (∀ x : ℝ, (∃ x0, xPrev = some x0 ∧ x ≤ x0) →
        ∀ e ∈ tl, e.2.1 * x + e.2.2 ≤ mPrev * x + cPrev) ∧
      (∀ x : ℝ, (∀ x0, xPrev = some x0 → x0 ≤ x) →
        let mc := Segmented.evalAux (mPrev, cPrev) pairs x
        (mc = (mPrev, cPrev) ∨ ∃ e ∈ tl, mc = e.2) ∧
        mPrev * x + cPrev ≤ mc.1 * x + mc.2 ∧
        ∀ e ∈ tl, e.2.1 * x + e.2.2 ≤ mc.1 * x + mc.2) := by
  classical
  intro tl
  induction tl with
  | nil =>
    intro xPrev mPrev cPrev _
    simp only [List.map_nil, List.not_mem_nil, false_imp_iff, implies_true,
      PLChain.ContinuousAux, Segmented.evalAux, le_refl, true_and]
    exact ⟨List.Pairwise.nil, fun _ _ ↦ ⟨Or.inl trivial, trivial⟩⟩
  | cons hd tl ih =>
    intro xPrev mPrev cPrev hr
    rcases hd with ⟨xCur, mCur, cCur⟩
    rcases hr with ⟨x1, hx1, hm_lt, hx1_eq, hprev_lt, htl_v⟩
    subst hx1
    have hrec := ih (some x1) mCur cCur htl_v
    have hagree : mPrev * x1 + cPrev = mCur * x1 + cCur := by
      have hpos : 0 < mCur - mPrev := sub_pos.mpr hm_lt
      have hmul : (mCur - mPrev) * x1 = cPrev - cCur := by
        rw [hx1_eq]; field_simp [hpos.ne']
      linarith
    have hstep_le : ∀ x : ℝ, x ≤ x1 → mCur * x + cCur ≤ mPrev * x + cPrev := by
      intro x hx
      have hpos : 0 < mCur - mPrev := sub_pos.mpr hm_lt
      have h1 : (mCur - mPrev) * x ≤ (mCur - mPrev) * x1 := mul_le_mul_of_nonneg_left hx hpos.le
      linarith
    have hstep_ge : ∀ x : ℝ, x1 ≤ x → mPrev * x + cPrev ≤ mCur * x + cCur := by
      intro x hx
      have hpos : 0 < mCur - mPrev := sub_pos.mpr hm_lt
      have h1 : (mCur - mPrev) * x1 ≤ (mCur - mPrev) * x := mul_le_mul_of_nonneg_left hx hpos.le
      linarith
    simp only [List.map_cons, Option.getD_some]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨hrec.2.1 x1 rfl, hrec.1⟩
    · intro x0 hx0 p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hprev_lt x0 hx0
      · exact (hprev_lt x0 hx0).trans (hrec.2.1 x1 rfl p hp')
    · exact ⟨hagree, hrec.2.2.1⟩
    · rintro x ⟨x0, hx0, hxx0⟩ e he
      have hxx1 : x ≤ x1 := hxx0.trans (hprev_lt x0 hx0).le
      rcases List.mem_cons.mp he with rfl | he'
      · exact hstep_le x hxx1
      · exact (hrec.2.2.2.1 x ⟨x1, rfl, hxx1⟩ e he').trans (hstep_le x hxx1)
    · intro x _
      simp only [Segmented.evalAux]
      by_cases hlt : x < x1
      · simp only [hlt, ↓reduceIte]
        refine ⟨Or.inl trivial, le_rfl, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact hstep_le x hlt.le
        · exact (hrec.2.2.2.1 x ⟨x1, rfl, hlt.le⟩ e he').trans (hstep_le x hlt.le)
      · simp only [hlt, ↓reduceIte]
        have hx1_le : x1 ≤ x := not_lt.mp hlt
        have hr_x := hrec.2.2.2.2 x (fun a ha ↦ by cases ha; exact hx1_le)
        refine ⟨?_, (hstep_ge x hx1_le).trans hr_x.2.1, fun e he ↦ ?_⟩
        · rcases hr_x.1 with heq | ⟨e, he, hmc⟩
          · exact Or.inr ⟨(some x1, mCur, cCur), List.mem_cons_self, heq⟩
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hmc⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hr_x.2.1
          · exact hr_x.2.2 e he'

private theorem stackToChain_spec {stk : List (Option ℝ × ℝ × ℝ)}
    (hstk : StackValid stk) (hne : stk ≠ []) :
    let ch := stackToChain (0, 0) stk
    ch.ContinuousValid ∧
    ch.rest.length + 1 = stk.length ∧
    ∀ x : ℝ,
      (∃ e ∈ stk, ch.evalAt x = e.2.1 * x + e.2.2) ∧
      (∀ e ∈ stk, e.2.1 * x + e.2.2 ≤ ch.evalAt x) := by
  rcases stackValid_rev stk hstk hne with ⟨m0, c0, tl, hrev, hrv, _⟩
  have hprops := revValidAux_chain_props tl none m0 c0 hrv
  have hch_eq : stackToChain (0, 0) stk =
      ⟨(m0, c0), tl.map (fun e ↦ (e.1.getD 0, (e.2.1, e.2.2)))⟩ := by
    unfold stackToChain; rw [hrev]; rfl
  rw [hch_eq]
  refine ⟨⟨hprops.1, hprops.2.2.1⟩, ?_, ?_⟩
  · have hlen := congr_arg List.length hrev
    simp only [List.length_reverse, List.length_cons] at hlen
    simp [hlen]
  · intro x
    have hx := hprops.2.2.2.2 x (by simp)
    unfold PLChain.evalAt Segmented.eval
    dsimp only
    constructor
    · rcases hx.1 with heq | ⟨e, he, hmc⟩
      · refine ⟨(none, m0, c0), ?_, by rw [heq]⟩
        rw [← List.mem_reverse, hrev]; exact List.mem_cons_self
      · refine ⟨e, ?_, by rw [hmc]⟩
        rw [← List.mem_reverse, hrev]; exact List.mem_cons_of_mem _ he
    · intro e he
      rw [← List.mem_reverse, hrev, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hx.2.1
      · exact hx.2.2 e he'

/-- Build the exact upper (convex) piecewise-linear envelope `x ↦ max_{(m,c) ∈ lines} (m*x + c)`
of a list of 2D lines in `O(k log k)` amortized Real-RAM ticks (`none` iff `lines = []`). -/
public noncomputable def buildUpperEnv2DT (lines : List (ℝ × ℝ)) : TimeM ℕ (Option PLChain) := by
  classical
  exact match lines with
  | [] => stepT 1 none
  | _ :: _ => do
    let lexLines ← mapT (fun mc : ℝ × ℝ ↦ stepT 1 (toLex mc)) lines
    let sorted ← mergeSortLexT lexLines
    let stk ← envPushLoopT [] sorted
    TimeM.tick (stk.length + 1)
    pure (some (stackToChain (0, 0) stk))

public theorem buildUpperEnv2DT_spec (lines : List (ℝ × ℝ)) :
    (lines = [] → (buildUpperEnv2DT lines).ret = none) ∧
    (lines ≠ [] → ∃ ch : PLChain,
      (buildUpperEnv2DT lines).ret = some ch ∧
      ch.ContinuousValid ∧
      ch.rest.length + 1 ≤ lines.length ∧
      ∀ x : ℝ,
        (∃ mc ∈ lines, ch.evalAt x = mc.1 * x + mc.2) ∧
        (∀ mc ∈ lines, mc.1 * x + mc.2 ≤ ch.evalAt x)) ∧
    (buildUpperEnv2DT lines).time ≤
      lines.length * Nat.clog 2 lines.length + 8 * lines.length + 10 := by
  classical
  cases lines with
  | nil =>
    simp [buildUpperEnv2DT]
  | cons p ps =>
    unfold buildUpperEnv2DT
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, ret_mapT, ret_stepT]
    set lines := p :: ps
    set lexLines := lines.map (fun mc : ℝ × ℝ ↦ toLex mc)
    have hlex_len : lexLines.length = lines.length := List.length_map _
    set sorted := (mergeSortLexT lexLines).ret
    have hperm : sorted.Perm lexLines := mergeSortLexT_perm lexLines
    have hpw : sorted.Pairwise (· ≤ ·) := mergeSortLexT_sorted lexLines
    have hslen : sorted.length = lines.length := (mergeSortLexT_length lexLines).trans hlex_len
    have hs_ne : sorted ≠ [] := by
      intro h0; rw [h0] at hslen; simp [lines] at hslen
    have hloop := envPushLoopT_spec sorted [] trivial hpw (by simp)
    have hloop_lt := envPushLoopT_len_and_time [] sorted
    set stk := (envPushLoopT [] sorted).ret
    have hstk_ne : stk ≠ [] := hloop.2.1 hs_ne
    have hch := stackToChain_spec hloop.1 hstk_ne
    refine ⟨fun h ↦ absurd h (List.cons_ne_nil _ _), fun _ ↦ ?_, ?_⟩
    · refine ⟨stackToChain (0, 0) stk, rfl, hch.1, ?_, fun x ↦ ?_⟩
      · have hlen1 := hch.2.1
        have hlen2 : stk.length ≤ lines.length := by simpa [hslen] using hloop_lt.1
        omega
      · constructor
        · rcases (hch.2.2 x).1 with ⟨e, he_stk, heval⟩
          have he_s : toLex e.2 ∈ sorted := (hloop.2.2.1 e he_stk).resolve_left (by simp)
          have he_l : toLex e.2 ∈ lexLines := hperm.mem_iff.mp he_s
          rcases List.mem_map.mp he_l with ⟨mc, hmc, heq⟩
          have hmc_eq : mc = e.2 := heq
          exact ⟨mc, hmc, hmc_eq ▸ heval⟩
        · intro mc hmc
          have hmc_s : toLex mc ∈ sorted :=
            hperm.symm.mem_iff.mp (List.mem_map.mpr ⟨mc, hmc, rfl⟩)
          rcases hloop.2.2.2.2 (toLex mc) hmc_s x with ⟨e', he', hle'⟩
          exact hle'.trans ((hch.2.2 x).2 e' he')
    · have ht1 := time_mapT_le (fun mc : ℝ × ℝ ↦ stepT 1 (toLex mc)) 1
        (fun _ ↦ by simp [time_stepT]) lines
      have ht2 : (mergeSortLexT lexLines).time ≤ lines.length * Nat.clog 2 lines.length := by
        simpa [hlex_len] using time_mergeSortLexT_le lexLines
      have ht3 : (envPushLoopT [] sorted).time + stk.length ≤ 4 * lines.length + 1 := by
        simpa [hslen] using hloop_lt.2
      omega

/-- Build the exact lower (concave) piecewise-linear envelope `x ↦ min_{(m,c) ∈ lines} (m*x + c)`
of a list of 2D lines in `O(k log k)` amortized Real-RAM ticks (`none` iff `lines = []`). -/
public noncomputable def buildLowerEnv2DT (lines : List (ℝ × ℝ)) : TimeM ℕ (Option PLChain) := do
  let negLines ← mapT (fun mc : ℝ × ℝ ↦ stepT 1 (-mc.1, -mc.2)) lines
  let upOpt ← buildUpperEnv2DT negLines
  TimeM.tick (lines.length + 1)
  pure (upOpt.map PLChain.neg)

public theorem buildLowerEnv2DT_spec (lines : List (ℝ × ℝ)) :
    (lines = [] → (buildLowerEnv2DT lines).ret = none) ∧
    (lines ≠ [] → ∃ ch : PLChain,
      (buildLowerEnv2DT lines).ret = some ch ∧
      ch.ContinuousValid ∧
      ch.rest.length + 1 ≤ lines.length ∧
      ∀ x : ℝ,
        (∃ mc ∈ lines, ch.evalAt x = mc.1 * x + mc.2) ∧
        (∀ mc ∈ lines, ch.evalAt x ≤ mc.1 * x + mc.2)) ∧
    (buildLowerEnv2DT lines).time ≤
      lines.length * Nat.clog 2 lines.length + 12 * lines.length + 14 := by
  unfold buildLowerEnv2DT
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, add_zero, ret_mapT, ret_stepT]
  set negLines := lines.map (fun mc : ℝ × ℝ ↦ (-mc.1, -mc.2))
  have hneg_len : negLines.length = lines.length := List.length_map _
  have hup := buildUpperEnv2DT_spec negLines
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have hneg_nil : negLines = [] := by simp [negLines, hnil]
    rw [hup.1 hneg_nil]; rfl
  · intro hne
    have hneg_ne : negLines ≠ [] := by intro h0; apply hne; exact List.map_eq_nil_iff.mp h0
    rcases hup.2.1 hneg_ne with ⟨chUp, hchUp_eq, hchUp_v, hchUp_len, hchUp_eval⟩
    refine ⟨chUp.neg, by rw [hchUp_eq]; rfl, chUp.neg_continuousValid hchUp_v, ?_, fun x ↦ ?_⟩
    · have h1 : chUp.neg.rest.length = chUp.rest.length := List.length_map _
      omega
    · constructor
      · rcases (hchUp_eval x).1 with ⟨nmc, hnmc, hev⟩
        rcases List.mem_map.mp hnmc with ⟨mc, hmc, rfl⟩
        refine ⟨mc, hmc, ?_⟩
        rw [chUp.neg_evalAt, hev]; dsimp only; ring
      · intro mc hmc
        have hle := (hchUp_eval x).2 (-mc.1, -mc.2) (List.mem_map.mpr ⟨mc, hmc, rfl⟩)
        rw [chUp.neg_evalAt]; dsimp only at hle; linarith
  · have ht1 := time_mapT_le (fun mc : ℝ × ℝ ↦ stepT 1 (-mc.1, -mc.2)) 1
      (fun _ ↦ by simp [time_stepT]) lines
    have ht2 := hup.2.2
    rw [hneg_len] at ht2
    omega

end Papers.arxiv_2607_19754
