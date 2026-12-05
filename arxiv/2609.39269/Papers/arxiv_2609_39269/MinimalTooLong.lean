module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Defs

/-!
# Minimal Too-Long Paths and Path-Based Refinement

This module provides an indexed prefix/suffix decomposition API on `TauCeti.ArrowWalk`,
monotonicity of relaxed arrival times, and formalizes Sections 4.1–4.2 of the paper:

- Properties and characterization of minimal too-long paths in terms of lateness $\Delta_L$ and
  slack consumption $\Delta_S$ (Observation `used-buffer-lateness-minimal-tlp`, Lemma
  `used-buffer-lateness-minimal-tlp-equiv`, Observation `minimal-tlp-and-rtl-properties`).
- Time-point characterization of $\mathcal{T}$-relaxed too-long paths and feasible arc intervals
  $I_W(i)$ (Lemma `lemma:relaxedtoolongtimepoints`).
- Feasibility equivalence of the path-based binary integer program (`mip:pathbased`).
- Real arrival-time elimination criterion (Theorem `theorem:real_arrival_time_eliminates`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

/-! ### Part 1: Indexed Walk-Split API -/

section WalkSplit

variable {α : Type*} {D : Digraph α}

lemma arrowWalk_nil_comp {u v : α} (W : ArrowWalk D.AdjHom u v) :
    (ArrowWalk.nil (Q := D.AdjHom) u).comp W = W :=
  @Quiver.Path.nil_comp α ⟨D.AdjHom⟩ u v W

lemma arrowWalk_comp_assoc {a b c d : α} (p : ArrowWalk D.AdjHom a b)
    (q : ArrowWalk D.AdjHom b c) (r : ArrowWalk D.AdjHom c d) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  @Quiver.Path.comp_assoc α ⟨D.AdjHom⟩ a b c d p q r

lemma arrowWalk_length_comp {a b c : α} (p : ArrowWalk D.AdjHom a b)
    (q : ArrowWalk D.AdjHom b c) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp α ⟨D.AdjHom⟩ a b p c q

/-- Prefix/suffix decomposition of an `ArrowWalk` at index `i`. -/
structure WalkSplit {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) where
  /-- The `i`-th vertex along `W`. -/
  mid : α
  /-- Prefix walk of length `i` from `u` to `mid`. -/
  pref : ArrowWalk D.AdjHom u mid
  /-- Suffix walk from `mid` to `v`. -/
  suff : ArrowWalk D.AdjHom mid v
  /-- The prefix has length `i`. -/
  pref_length : pref.length = i
  /-- Composing prefix and suffix recovers `W`. -/
  comp_eq : pref.comp suff = W

/-- Decompose a walk `W` into a prefix of length `i` and the remaining suffix. -/
def walkSplit : ∀ {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ), i ≤ W.length → WalkSplit W i
  | u, _, @Quiver.Path.nil _ .(_) _, _, hi =>
    { mid := u
      pref := ArrowWalk.nil (Q := D.AdjHom) u
      suff := ArrowWalk.nil (Q := D.AdjHom) u
      pref_length := by change 0 = _; exact (Nat.le_zero.mp hi).symm
      comp_eq := rfl }
  | _, _, @Quiver.Path.cons _ .(_) _ _ x W' e, i, hi =>
    if h : i ≤ ArrowWalk.length (Q := D.AdjHom) W' then
      let s := walkSplit W' i h
      { mid := s.mid
        pref := s.pref
        suff := s.suff.cons e
        pref_length := s.pref_length
        comp_eq := congrArg (fun p => p.cons e) s.comp_eq }
    else
      { mid := x
        pref := ArrowWalk.cons (Q := D.AdjHom) W' e
        suff := ArrowWalk.nil (Q := D.AdjHom) x
        pref_length := by
          change ArrowWalk.length (Q := D.AdjHom) W' + 1 = i
          have : i ≤ ArrowWalk.length (Q := D.AdjHom) W' + 1 := hi
          omega
        comp_eq := rfl }

lemma walkSplit_cons_of_le {u t x : α} (W : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x)
    {i : ℕ} (hi : i ≤ W.length) (hi' : i ≤ (W.cons e).length) :
    walkSplit (W.cons e) i hi' =
      ⟨(walkSplit W i hi).mid, (walkSplit W i hi).pref, (walkSplit W i hi).suff.cons e,
        (walkSplit W i hi).pref_length,
        congrArg (fun p => p.cons e) (walkSplit W i hi).comp_eq⟩ := by
  simp [walkSplit, hi]

lemma walkSplit_length_eq :
    ∀ {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length),
      walkSplit W W.length hi =
        ⟨v, W, ArrowWalk.nil (Q := D.AdjHom) v, rfl, rfl⟩
  | _, _, @Quiver.Path.nil _ .(_) _, hi => walkSplit.eq_1 _ _ hi
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ W' e, hi => by
    rw [walkSplit.eq_2]
    have hnot : ¬ ArrowWalk.length (Q := D.AdjHom) (ArrowWalk.cons (Q := D.AdjHom) W' e) ≤
        ArrowWalk.length (Q := D.AdjHom) W' := by
      change ¬ ArrowWalk.length (Q := D.AdjHom) W' + 1 ≤ ArrowWalk.length (Q := D.AdjHom) W'
      omega
    exact dite_eq_right hnot

lemma walkSplit_comp_left {u m v : α} (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v)
    (hi : p.length ≤ (p.comp q).length) :
    walkSplit (p.comp q) p.length hi = ⟨m, p, q, rfl, rfl⟩ := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction q with
  | nil => exact walkSplit_length_eq p hi
  | cons q' e ih =>
    have hle : p.length ≤ (p.comp q').length := by
      rw [arrowWalk_length_comp]; omega
    change walkSplit ((p.comp q').cons e) p.length hi = _
    rw [walkSplit_cons_of_le (p.comp q') e hle hi]
    have h := ih hle
    revert h
    generalize walkSplit (p.comp q') p.length hle = s
    rintro rfl
    rfl

lemma walkSplit_of_comp {u m v : α} {W : ArrowWalk D.AdjHom u v}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v)
    (hW : p.comp q = W) (hi : p.length ≤ W.length) :
    walkSplit W p.length hi = ⟨m, p, q, rfl, hW⟩ := by
  subst hW
  exact walkSplit_comp_left p q hi

lemma walkSplit_unique {u v : α} {W : ArrowWalk D.AdjHom u v} {i : ℕ}
    (s : WalkSplit W i) (hi : i ≤ W.length) :
    walkSplit W i hi = s := by
  rcases s with ⟨m, p, q, rfl, hcomp⟩
  exact walkSplit_of_comp p q hcomp hi

lemma walkSplit_unique_mid {u v : α} {W : ArrowWalk D.AdjHom u v} {i : ℕ}
    (s : WalkSplit W i) (hi : i ≤ W.length) :
    (walkSplit W i hi).mid = s.mid := by
  rw [walkSplit_unique s hi]

lemma walkSplit_zero_eq {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    walkSplit W 0 hi =
      ⟨u, ArrowWalk.nil (Q := D.AdjHom) u, W, rfl, arrowWalk_nil_comp W⟩ :=
  walkSplit_of_comp (ArrowWalk.nil (Q := D.AdjHom) u) W (arrowWalk_nil_comp W) hi

@[simp]
lemma walkSplit_zero_mid {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    (walkSplit W 0 hi).mid = u := by
  rw [walkSplit_zero_eq W hi]

lemma walkSplit_zero_pref {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    HEq (walkSplit W 0 hi).pref (ArrowWalk.nil (Q := D.AdjHom) u) := by
  rw [walkSplit_zero_eq W hi]

lemma walkSplit_zero_suff {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    HEq (walkSplit W 0 hi).suff W := by
  rw [walkSplit_zero_eq W hi]

@[simp]
lemma walkSplit_length_mid {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    (walkSplit W W.length hi).mid = v := by
  rw [walkSplit_length_eq W hi]

lemma walkSplit_length_pref {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    HEq (walkSplit W W.length hi).pref W := by
  rw [walkSplit_length_eq W hi]

lemma walkSplit_length_suff {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    HEq (walkSplit W W.length hi).suff (ArrowWalk.nil (Q := D.AdjHom) v) := by
  rw [walkSplit_length_eq W hi]

lemma walkSplit_suff_length {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) :
    (walkSplit W i hi).suff.length = W.length - i := by
  have hlen : (walkSplit W i hi).pref.length + (walkSplit W i hi).suff.length = W.length := by
    rw [← arrowWalk_length_comp, (walkSplit W i hi).comp_eq]
  have hp := (walkSplit W i hi).pref_length
  omega

private lemma exists_first_edge {a b : α} (q : ArrowWalk D.AdjHom a b) (hq : 0 < q.length) :
    ∃ (c : α) (e : D.AdjHom a c) (q' : ArrowWalk D.AdjHom c b),
      q = ((ArrowWalk.nil (Q := D.AdjHom) a).cons e).comp q' := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction q with
  | nil => simp at hq
  | cons q₀ e₀ ih =>
    cases q₀ with
    | nil => exact ⟨_, e₀, ArrowWalk.nil (Q := D.AdjHom) _, rfl⟩
    | cons q₁ e₁ =>
      obtain ⟨c, e, q', hq'⟩ := ih (Nat.succ_pos _)
      exact ⟨c, e, q'.cons e₀, congrArg (fun p => p.cons e₀) hq'⟩

lemma walkSplit_step {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) :
    ∃ e : D.AdjHom (walkSplit W i hi.le).mid (walkSplit W (i + 1) hi).mid,
      (walkSplit W (i + 1) hi).pref = (walkSplit W i hi.le).pref.cons e ∧
      (walkSplit W i hi.le).suff =
        ((ArrowWalk.nil (Q := D.AdjHom) _).cons e).comp (walkSplit W (i + 1) hi).suff := by
  set s := walkSplit W i hi.le
  have hsuff_pos : 0 < s.suff.length := by rw [walkSplit_suff_length W i hi.le]; omega
  obtain ⟨c, e, q', hq'⟩ := exists_first_edge s.suff hsuff_pos
  have hW : (s.pref.cons e).comp q' = W := by
    calc (s.pref.cons e).comp q'
        = (s.pref.comp ((ArrowWalk.nil (Q := D.AdjHom) s.mid).cons e)).comp q' := rfl
      _ = s.pref.comp (((ArrowWalk.nil (Q := D.AdjHom) s.mid).cons e).comp q') :=
          arrowWalk_comp_assoc _ _ _
      _ = s.pref.comp s.suff := by rw [← hq']
      _ = W := s.comp_eq
  have hlen : (s.pref.cons e).length = i + 1 := by
    change s.pref.length + 1 = i + 1; rw [s.pref_length]
  have hsplit : walkSplit W (i + 1) hi = ⟨c, s.pref.cons e, q', hlen, hW⟩ :=
    walkSplit_unique ⟨c, s.pref.cons e, q', hlen, hW⟩ hi
  have hgoal : ∀ (t : WalkSplit W (i + 1)), t = ⟨c, s.pref.cons e, q', hlen, hW⟩ →
      ∃ e' : D.AdjHom s.mid t.mid,
        t.pref = s.pref.cons e' ∧
        s.suff = ((ArrowWalk.nil (Q := D.AdjHom) _).cons e').comp t.suff := by
    rintro t rfl; exact ⟨e, rfl, hq'⟩
  exact hgoal _ hsplit

lemma walkSplit_mid_adj {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) :
    D.Adj (walkSplit W i hi.le).mid (walkSplit W (i + 1) hi).mid :=
  (walkSplit_step W i hi).choose.down

lemma walkSplit_pref_succ {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) :
    (walkSplit W (i + 1) hi).pref =
      (walkSplit W i hi.le).pref.cons ⟨walkSplit_mid_adj W i hi⟩ := by
  obtain ⟨e, hp, -⟩ := walkSplit_step W i hi
  have he : e = ⟨walkSplit_mid_adj W i hi⟩ := rfl
  rw [← he]; exact hp

lemma walkSplit_suff_eq_cons_comp {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ)
    (hi : i < W.length) :
    (walkSplit W i hi.le).suff =
      ((ArrowWalk.nil (Q := D.AdjHom) _).cons ⟨walkSplit_mid_adj W i hi⟩).comp
        (walkSplit W (i + 1) hi).suff := by
  obtain ⟨e, -, hs⟩ := walkSplit_step W i hi
  have he : e = ⟨walkSplit_mid_adj W i hi⟩ := rfl
  rw [← he]; exact hs

lemma walkSplit_subwalk {u v : α} (W : ArrowWalk D.AdjHom u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ W.length) :
    ∃ q : ArrowWalk D.AdjHom (walkSplit W i (hij.trans hj)).mid (walkSplit W j hj).mid,
      q.length = j - i ∧
      (walkSplit W i (hij.trans hj)).pref.comp q = (walkSplit W j hj).pref ∧
      ((walkSplit W i (hij.trans hj)).pref.comp q).comp (walkSplit W j hj).suff = W := by
  set sj := walkSplit W j hj
  have hi_pref : i ≤ sj.pref.length := by rw [sj.pref_length]; exact hij
  set si' := walkSplit sj.pref i hi_pref
  have hW : si'.pref.comp (si'.suff.comp sj.suff) = W := by
    rw [← arrowWalk_comp_assoc, si'.comp_eq, sj.comp_eq]
  have hsi : walkSplit W i (hij.trans hj) =
      ⟨si'.mid, si'.pref, si'.suff.comp sj.suff, si'.pref_length, hW⟩ :=
    walkSplit_unique ⟨si'.mid, si'.pref, si'.suff.comp sj.suff, si'.pref_length, hW⟩
      (hij.trans hj)
  have hgoal : ∀ (t : WalkSplit W i),
      t = ⟨si'.mid, si'.pref, si'.suff.comp sj.suff, si'.pref_length, hW⟩ →
      ∃ q : ArrowWalk D.AdjHom t.mid sj.mid,
        q.length = j - i ∧ t.pref.comp q = sj.pref ∧ (t.pref.comp q).comp sj.suff = W := by
    rintro t rfl
    exact ⟨si'.suff, by rw [walkSplit_suff_length sj.pref i hi_pref, sj.pref_length],
      si'.comp_eq, by rw [si'.comp_eq, sj.comp_eq]⟩
  exact hgoal _ hsi

/-- The `i`-th vertex along an `ArrowWalk`. -/
def walkVertex {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) : α :=
  (walkSplit W i hi).mid

lemma walkVertex_def {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) :
    walkVertex W i hi = (walkSplit W i hi).mid := by rfl

@[simp]
lemma walkVertex_zero {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    walkVertex W 0 hi = u :=
  walkSplit_zero_mid W hi

@[simp]
lemma walkVertex_length {u v : α} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    walkVertex W W.length hi = v :=
  walkSplit_length_mid W hi

lemma walkVertex_eq_of_eq {u v : α} (W : ArrowWalk D.AdjHom u v) {i j : ℕ}
    (hi : i ≤ W.length) (hj : j ≤ W.length) (h : i = j) :
    walkVertex W i hi = walkVertex W j hj := by
  subst h; rfl

lemma walkVertex_of_comp {u m v : α} {W : ArrowWalk D.AdjHom u v}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v)
    (hW : p.comp q = W) (hi : p.length ≤ W.length) :
    walkVertex W p.length hi = m := by
  rw [walkVertex_def, walkSplit_of_comp p q hW hi]

lemma walkVertex_adj {u v : α} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) :
    D.Adj (walkVertex W i hi.le) (walkVertex W (i + 1) hi) :=
  walkSplit_mid_adj W i hi

end WalkSplit

/-! ### Walk Accessors and Relaxed Arrival Time Monotonicity -/

namespace SNDInstance

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

lemma realArrivalTime_eq_edt_add_walkDuration (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (q : ArrowWalk D.AdjHom u v) :
    I.realArrivalTime q = I.edt u.2 u.1 + I.walkDuration q := by
  have h := I.realArrivalTime_comp (ArrowWalk.nil (Q := D.AdjHom) u) q
  rw [I.realArrivalTime_nil, arrowWalk_nil_comp] at h
  exact h

/-- Real arrival time $t_W(i)$ at the `i`-th vertex of a walk `W`. -/
noncomputable def walkRealTime (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) : ℕ :=
  I.realArrivalTime (walkSplit W i hi).pref

lemma walkRealTime_def (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) :
    I.walkRealTime W i hi = I.realArrivalTime (walkSplit W i hi).pref := by rfl

@[simp]
lemma walkRealTime_zero (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    I.walkRealTime W 0 hi = I.edt u.2 u.1 := by
  rw [walkRealTime_def, walkSplit_zero_eq W hi]
  exact I.realArrivalTime_nil u

@[simp]
lemma walkRealTime_length (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    I.walkRealTime W W.length hi = I.realArrivalTime W := by
  rw [walkRealTime_def, walkSplit_length_eq W hi]

lemma walkRealTime_eq_of_eq (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) {i j : ℕ}
    (hi : i ≤ W.length) (hj : j ≤ W.length) (h : i = j) :
    I.walkRealTime W i hi = I.walkRealTime W j hj := by
  subst h; rfl

lemma walkRealTime_of_comp (I : SNDInstance V K) {D : Digraph (V × K)}
    {u m v : V × K} {W : ArrowWalk D.AdjHom u v}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v)
    (hW : p.comp q = W) (hi : p.length ≤ W.length) :
    I.walkRealTime W p.length hi = I.realArrivalTime p := by
  rw [walkRealTime_def, walkSplit_of_comp p q hW hi]

lemma walkRealTime_succ (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) :
    I.walkRealTime W (i + 1) hi =
      I.walkRealTime W i hi.le +
        I.travelTime (walkVertex W i hi.le).1 (walkVertex W (i + 1) hi).1 := by
  rw [walkRealTime_def, walkSplit_pref_succ W i hi, I.realArrivalTime_cons]
  rfl

/-- Timed dispatch node $w_i = (u_i, t_W(i))$ at index `i` of a walk `W`. -/
noncomputable def walkTimedNode (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) : (V × K) × ℕ :=
  (walkVertex W i hi, I.walkRealTime W i hi)

lemma walkTimedNode_def (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i ≤ W.length) :
    I.walkTimedNode W i hi = (walkVertex W i hi, I.walkRealTime W i hi) := by rfl

@[simp]
lemma walkTimedNode_zero (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    I.walkTimedNode W 0 hi = (u, I.edt u.2 u.1) := by
  simp [walkTimedNode_def]

@[simp]
lemma walkTimedNode_length (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    I.walkTimedNode W W.length hi = (v, I.realArrivalTime W) := by
  simp [walkTimedNode_def]

/-- Relaxed arrival time $\pi_W(i)$ at the `i`-th vertex of a walk `W`. -/
noncomputable def walkRelaxedTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v)
    (i : ℕ) (hi : i ≤ W.length) : ℕ :=
  I.relaxedArrivalTime T (walkSplit W i hi).pref

lemma walkRelaxedTime_def (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v)
    (i : ℕ) (hi : i ≤ W.length) :
    I.walkRelaxedTime T W i hi = I.relaxedArrivalTime T (walkSplit W i hi).pref := by rfl

@[simp]
lemma walkRelaxedTime_zero (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : 0 ≤ W.length) :
    I.walkRelaxedTime T W 0 hi = I.edt u.2 u.1 := by
  rw [walkRelaxedTime_def, walkSplit_zero_eq W hi]
  exact I.relaxedArrivalTime_nil T u

@[simp]
lemma walkRelaxedTime_length (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hi : W.length ≤ W.length) :
    I.walkRelaxedTime T W W.length hi = I.relaxedArrivalTime T W := by
  rw [walkRelaxedTime_def, walkSplit_length_eq W hi]

lemma walkRelaxedTime_eq_of_eq (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) {i j : ℕ}
    (hi : i ≤ W.length) (hj : j ≤ W.length) (h : i = j) :
    I.walkRelaxedTime T W i hi = I.walkRelaxedTime T W j hj := by
  subst h; rfl

lemma walkRelaxedTime_of_comp (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u m v : V × K} {W : ArrowWalk D.AdjHom u v}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v)
    (hW : p.comp q = W) (hi : p.length ≤ W.length) :
    I.walkRelaxedTime T W p.length hi = I.relaxedArrivalTime T p := by
  rw [walkRelaxedTime_def, walkSplit_of_comp p q hW hi]

lemma walkRelaxedTime_succ (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v)
    (i : ℕ) (hi : i < W.length) :
    I.walkRelaxedTime T W (i + 1) hi =
      T.roundDown (walkVertex W i hi.le).1 (walkVertex W (i + 1) hi).1
        (I.walkRelaxedTime T W i hi.le) +
      I.travelTime (walkVertex W i hi.le).1 (walkVertex W (i + 1) hi).1 := by
  rw [walkRelaxedTime_def, walkSplit_pref_succ W i hi, I.relaxedArrivalTime_cons]
  rfl

/-- Relaxed arrival time along a walk `q` starting from an arbitrary initial arrival time `t`. -/
def relaxedArrivalTimeFrom (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (t : ℕ) : ∀ {u v : V × K}, ArrowWalk D.AdjHom u v → ℕ
  | _, _, @Quiver.Path.nil _ .(_) _ => t
  | _, _, @Quiver.Path.cons _ .(_) _ a b p _ =>
      T.roundDown a.1 b.1 (I.relaxedArrivalTimeFrom T t p) + I.travelTime a.1 b.1

@[simp]
lemma relaxedArrivalTimeFrom_nil (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (t : ℕ) (u : V × K) :
    I.relaxedArrivalTimeFrom T t (ArrowWalk.nil (Q := D.AdjHom) u) = t := by
  simp [relaxedArrivalTimeFrom]

@[simp]
lemma relaxedArrivalTimeFrom_cons (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (t : ℕ) {u a b : V × K}
    (p : ArrowWalk D.AdjHom u a) (e : D.AdjHom a b) :
    I.relaxedArrivalTimeFrom T t (p.cons e) =
      T.roundDown a.1 b.1 (I.relaxedArrivalTimeFrom T t p) + I.travelTime a.1 b.1 := by
  simp [relaxedArrivalTimeFrom]

lemma relaxedArrivalTimeFrom_mono (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {u v : V × K} (q : ArrowWalk D.AdjHom u v) :
    I.relaxedArrivalTimeFrom T t₁ q ≤ I.relaxedArrivalTimeFrom T t₂ q := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction q with
  | nil => simp [ht]
  | cons q e ih =>
    rename_i a b
    change I.relaxedArrivalTimeFrom T t₁ (ArrowWalk.cons q e) ≤
      I.relaxedArrivalTimeFrom T t₂ (ArrowWalk.cons q e)
    simp only [relaxedArrivalTimeFrom_cons]
    have hr := T.roundDown_mono a.1 b.1 ih
    omega

lemma relaxedArrivalTimeFrom_le_add_walkDuration (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (t : ℕ) {u v : V × K} (q : ArrowWalk D.AdjHom u v) :
    I.relaxedArrivalTimeFrom T t q ≤ t + I.walkDuration q := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    rename_i a b
    change I.relaxedArrivalTimeFrom T t (ArrowWalk.cons q e) ≤
      t + I.walkDuration (ArrowWalk.cons q e)
    simp only [relaxedArrivalTimeFrom_cons, walkDuration_cons]
    have hr := T.roundDown_le a.1 b.1 (I.relaxedArrivalTimeFrom T t q)
    omega

lemma relaxedArrivalTimeFrom_eq_relaxedArrivalTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (q : ArrowWalk D.AdjHom u v) :
    I.relaxedArrivalTimeFrom T (I.edt u.2 u.1) q = I.relaxedArrivalTime T q := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    change I.relaxedArrivalTimeFrom T (I.edt u.2 u.1) (ArrowWalk.cons q e) =
      I.relaxedArrivalTime T (ArrowWalk.cons q e)
    simp only [relaxedArrivalTimeFrom_cons, relaxedArrivalTime_cons, ih]

lemma relaxedArrivalTimeFrom_comp (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (t : ℕ) {u m v : V × K}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v) :
    I.relaxedArrivalTimeFrom T t (p.comp q) =
      I.relaxedArrivalTimeFrom T (I.relaxedArrivalTimeFrom T t p) q := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    change I.relaxedArrivalTimeFrom T t ((p.comp q).cons e) =
      I.relaxedArrivalTimeFrom T (I.relaxedArrivalTimeFrom T t p) (ArrowWalk.cons q e)
    simp only [relaxedArrivalTimeFrom_cons, ih]

lemma relaxedArrivalTime_comp (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u m v : V × K}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v) :
    I.relaxedArrivalTime T (p.comp q) =
      I.relaxedArrivalTimeFrom T (I.relaxedArrivalTime T p) q := by
  rw [← I.relaxedArrivalTimeFrom_eq_relaxedArrivalTime T (p.comp q),
    I.relaxedArrivalTimeFrom_comp, I.relaxedArrivalTimeFrom_eq_relaxedArrivalTime]

lemma relaxedArrivalTime_comp_le_real (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u m v : V × K}
    (p : ArrowWalk D.AdjHom u m) (q : ArrowWalk D.AdjHom m v) :
    I.relaxedArrivalTime T (p.comp q) ≤ I.relaxedArrivalTime T p + I.walkDuration q := by
  rw [I.relaxedArrivalTime_comp]
  exact I.relaxedArrivalTimeFrom_le_add_walkDuration T (I.relaxedArrivalTime T p) q

lemma relaxedArrivalTime_comp_mono (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u₁ u₂ m v : V × K}
    {p₁ : ArrowWalk D.AdjHom u₁ m} {p₂ : ArrowWalk D.AdjHom u₂ m}
    (h : I.relaxedArrivalTime T p₁ ≤ I.relaxedArrivalTime T p₂)
    (q : ArrowWalk D.AdjHom m v) :
    I.relaxedArrivalTime T (p₁.comp q) ≤ I.relaxedArrivalTime T (p₂.comp q) := by
  rw [I.relaxedArrivalTime_comp, I.relaxedArrivalTime_comp]
  exact I.relaxedArrivalTimeFrom_mono T h q

lemma relaxedArrivalTime_le_comp_of_edt_le (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u m v : V × K}
    {p : ArrowWalk D.AdjHom u m} (h : I.edt m.2 m.1 ≤ I.relaxedArrivalTime T p)
    (q : ArrowWalk D.AdjHom m v) :
    I.relaxedArrivalTime T q ≤ I.relaxedArrivalTime T (p.comp q) := by
  rw [I.relaxedArrivalTime_comp, ← I.relaxedArrivalTimeFrom_eq_relaxedArrivalTime T q]
  exact I.relaxedArrivalTimeFrom_mono T h q

end SNDInstance

/-! ### Part 2: Properties of Minimal Too-Long Paths -/

section MinimalTooLongProperties

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-- Slack consumption at the initial timed node of any walk is zero. -/
lemma slackConsumption_zero_eq_zero (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) :
    I.slackConsumption (I.walkTimedNode W 0 (Nat.zero_le _)) = 0 := by
  simp

/-- A minimal too-long path has strictly positive lateness at its final node. -/
lemma lateness_end_pos_of_isMinimalTooLong {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) :
    0 < I.lateness (I.walkTimedNode W W.length le_rfl) := by
  rw [SNDSolution.isMinimalTooLong_def] at hW
  have ht := (I.isTooLong_iff W).mp hW.2.1
  simp only [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply]
  omega

/-- A minimal too-long path has nonpositive lateness at every proper prefix node. -/
lemma lateness_prefix_nonpos_of_isMinimalTooLong {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) (i : ℕ) (hi : i < W.length) :
    I.lateness (I.walkTimedNode W i hi.le) ≤ 0 := by
  rw [SNDSolution.isMinimalTooLong_def] at hW
  set s := walkSplit W i hi.le
  have hdecomp : W = ((ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u).comp s.pref).comp s.suff := by
    rw [arrowWalk_nil_comp, s.comp_eq]
  have hnot := hW.2.2 (ArrowWalk.nil u) s.pref s.suff hdecomp (by rw [s.pref_length]; exact hi)
  simp only [SNDInstance.isTooLong_iff, not_lt] at hnot
  rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, walkVertex_def,
    SNDInstance.walkRealTime_def]
  change (I.realArrivalTime s.pref : ℤ) - I.ldt s.mid.2 s.mid.1 ≤ 0
  omega

/-- At every non-initial node of a minimal too-long path, slack consumption is at least the final
lateness. -/
lemma lateness_le_slackConsumption_of_isMinimalTooLong {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) (i : ℕ) (hi0 : 0 < i) (hi : i ≤ W.length) :
    I.lateness (I.walkTimedNode W W.length le_rfl) ≤
      I.slackConsumption (I.walkTimedNode W i hi) := by
  rw [SNDSolution.isMinimalTooLong_def] at hW
  set s := walkSplit W i hi
  have hdecomp : W = (s.pref.comp s.suff).comp (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) v) :=
    s.comp_eq.symm
  have hlen : s.suff.length < W.length := by rw [walkSplit_suff_length W i hi]; omega
  have hnot := hW.2.2 s.pref s.suff (ArrowWalk.nil v) hdecomp hlen
  simp only [SNDInstance.isTooLong_iff, not_lt] at hnot
  have hrealW : I.realArrivalTime W = I.realArrivalTime s.pref + I.walkDuration s.suff :=
    (congrArg I.realArrivalTime s.comp_eq.symm).trans (I.realArrivalTime_comp s.pref s.suff)
  have hrealSuff := I.realArrivalTime_eq_edt_add_walkDuration s.suff
  rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply,
    SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply, walkVertex_def,
    SNDInstance.walkRealTime_def]
  change (I.realArrivalTime W : ℤ) - I.ldt v.2 v.1 ≤
    (I.realArrivalTime s.pref : ℤ) - (I.edt s.mid.2 s.mid.1 : ℤ)
  omega

/-- Lateness and slack consumption properties of a minimal too-long path. -/
theorem isMinimalTooLong_lateness_and_slackConsumption {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) :
    0 < I.lateness (I.walkTimedNode W W.length le_rfl) ∧
    (∀ i (hi : i < W.length), I.lateness (I.walkTimedNode W i hi.le) ≤ 0) ∧
    I.slackConsumption (I.walkTimedNode W 0 (Nat.zero_le _)) = 0 ∧
    (∀ i, 0 < i → ∀ (hi : i ≤ W.length),
      I.lateness (I.walkTimedNode W W.length le_rfl) ≤
        I.slackConsumption (I.walkTimedNode W i hi)) :=
  ⟨lateness_end_pos_of_isMinimalTooLong hW,
    lateness_prefix_nonpos_of_isMinimalTooLong hW,
    slackConsumption_zero_eq_zero I W,
    lateness_le_slackConsumption_of_isMinimalTooLong hW⟩

/-- Characterization of minimal too-long paths via lateness and slack consumption. -/
theorem isMinimalTooLong_iff_lateness_slackConsumption {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsDispatchWalk W) :
    S.IsMinimalTooLong W ↔
      (∀ i (hi : i < W.length), I.lateness (I.walkTimedNode W i hi.le) ≤ 0) ∧
      0 < I.lateness (I.walkTimedNode W W.length le_rfl) ∧
      (∀ i, 0 < i → ∀ (hi : i ≤ W.length),
        I.lateness (I.walkTimedNode W W.length le_rfl) ≤
          I.slackConsumption (I.walkTimedNode W i hi)) := by
  constructor
  · intro hmin
    exact ⟨lateness_prefix_nonpos_of_isMinimalTooLong hmin,
      lateness_end_pos_of_isMinimalTooLong hmin,
      lateness_le_slackConsumption_of_isMinimalTooLong hmin⟩
  · rintro ⟨hpref, hend, hslack⟩
    rw [SNDSolution.isMinimalTooLong_def]
    refine ⟨hW, ?_, ?_⟩
    · simp only [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply] at hend
      rw [SNDInstance.isTooLong_iff]; omega
    · intro x y p₁ q p₂ hdecomp hqlen
      have hlenW : W.length = p₁.length + q.length + p₂.length := by
        rw [hdecomp, arrowWalk_length_comp, arrowWalk_length_comp]
      have hi_le : p₁.length ≤ W.length := by omega
      have hj_le : (p₁.comp q).length ≤ W.length := by rw [arrowWalk_length_comp]; omega
      have hmid_i : walkVertex W p₁.length hi_le = x :=
        walkVertex_of_comp p₁ (q.comp p₂)
          (by rw [← arrowWalk_comp_assoc, ← hdecomp]) hi_le
      have hreal_i : I.walkRealTime W p₁.length hi_le = I.realArrivalTime p₁ :=
        I.walkRealTime_of_comp p₁ (q.comp p₂)
          (by rw [← arrowWalk_comp_assoc, ← hdecomp]) hi_le
      have hmid_j : walkVertex W (p₁.comp q).length hj_le = y :=
        walkVertex_of_comp (p₁.comp q) p₂ hdecomp.symm hj_le
      have hreal_j : I.walkRealTime W (p₁.comp q).length hj_le = I.realArrivalTime (p₁.comp q) :=
        I.walkRealTime_of_comp (p₁.comp q) p₂ hdecomp.symm hj_le
      have hreal_q := I.realArrivalTime_eq_edt_add_walkDuration q
      have hreal_pq := I.realArrivalTime_comp p₁ q
      rw [SNDInstance.isTooLong_iff, not_lt]
      by_cases hj : (p₁.comp q).length < W.length
      · have hlat_j := hpref (p₁.comp q).length hj
        rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, hmid_j, hreal_j] at hlat_j
        have hedt_le : I.edt x.2 x.1 ≤ I.realArrivalTime p₁ := by
          by_cases hi0 : p₁.length = 0
          · cases p₁ with
            | nil => simp
            | cons _ _ => simp at hi0
          · have hsc := hslack p₁.length (Nat.pos_of_ne_zero hi0) hi_le
            rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply,
              SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
              hmid_i, hreal_i] at hsc
            rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply] at hend
            omega
        omega
      · have hp2_len : p₂.length = 0 := by rw [arrowWalk_length_comp] at hj; omega
        cases p₂ with
        | nil =>
          have hsc := hslack p₁.length (by omega) hi_le
          rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply,
            SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
            hmid_i, hreal_i] at hsc
          have hrealW : I.realArrivalTime W = I.realArrivalTime p₁ + I.walkDuration q := by
            rw [hdecomp]; exact hreal_pq
          omega
        | cons _ _ => simp at hp2_len

/-- Along a minimal too-long path that is $\mathcal{T}$-relaxed too-long, relaxed arrival times
strictly exceed earliest dispatch times at all nodes after the first. -/
theorem edt_lt_walkRelaxedTime_of_isMinimalTooLong {I : SNDInstance V K}
    {S : SNDSolution I} {T : TimeDiscretisation I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) (hR : I.IsRelaxedTooLong T W)
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ W.length) :
    I.edt (walkVertex W i hi).2 (walkVertex W i hi).1 < I.walkRelaxedTime T W i hi := by
  rw [SNDSolution.isMinimalTooLong_def] at hW
  set s := walkSplit W i hi
  have hdecomp : W = (s.pref.comp s.suff).comp (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) v) :=
    s.comp_eq.symm
  have hlen : s.suff.length < W.length := by rw [walkSplit_suff_length W i hi]; omega
  have hnot := hW.2.2 s.pref s.suff (ArrowWalk.nil v) hdecomp hlen
  simp only [SNDInstance.isTooLong_iff, not_lt] at hnot
  have hrealSuff := I.realArrivalTime_eq_edt_add_walkDuration s.suff
  have hrelW :
      I.relaxedArrivalTime T W ≤ I.relaxedArrivalTime T s.pref + I.walkDuration s.suff :=
    (congrArg (I.relaxedArrivalTime T) s.comp_eq.symm).le.trans
      (I.relaxedArrivalTime_comp_le_real T s.pref s.suff)
  simp only [SNDInstance.isRelaxedTooLong_iff] at hR
  rw [walkVertex_def, SNDInstance.walkRelaxedTime_def]
  change I.edt s.mid.2 s.mid.1 < I.relaxedArrivalTime T s.pref
  omega

end MinimalTooLongProperties

/-! ### Part 3: Path-Based Approaches -/

namespace SNDInstance

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-- Feasible time-point interval
$I_W(i+1) = [t_W(i) - \Delta_L(u_n, t_W(n)) + 1, t_W(i)] \cap \mathbb{N}$
for the `(i+1)`-th arc of a walk `W` (0-based arc index `i`). -/
noncomputable def walkArcInterval (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) : Finset ℕ :=
  (Finset.Iic (I.walkRealTime W i hi.le)).filter (fun t =>
    (I.walkRealTime W i hi.le : ℤ) - I.lateness (I.walkTimedNode W W.length le_rfl) + 1 ≤
      (t : ℤ))

@[simp]
lemma mem_walkArcInterval_iff (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) (i : ℕ) (hi : i < W.length) (t : ℕ) :
    t ∈ I.walkArcInterval W i hi ↔
      t ≤ I.walkRealTime W i hi.le ∧
      (I.walkRealTime W i hi.le : ℤ) - I.lateness (I.walkTimedNode W W.length le_rfl) + 1 ≤
        (t : ℤ) := by
  simp [walkArcInterval]

/-- Time-point characterization of $\mathcal{T}$-relaxed too-long paths for walks of positive
length. -/
theorem isRelaxedTooLong_iff_exists_timePoints (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hlen : 0 < W.length) :
    I.IsRelaxedTooLong T W ↔
      ∃ t : Fin W.length → ℕ,
        (∀ i : Fin W.length,
          t i ∈ T.points (walkVertex W i.1 i.2.le).1 (walkVertex W (i.1 + 1) i.2).1) ∧
        t ⟨0, hlen⟩ ≤ I.edt u.2 u.1 ∧
        (∀ (i : ℕ) (hi : i + 1 < W.length),
          t ⟨i + 1, hi⟩ ≤
            t ⟨i, by omega⟩ +
              I.travelTime (walkVertex W i (by omega)).1 (walkVertex W (i + 1) (by omega)).1) ∧
        I.ldt v.2 v.1 <
          (t ⟨W.length - 1, by omega⟩ +
            I.travelTime (walkVertex W (W.length - 1) (by omega)).1 v.1 : ℤ) := by
  constructor
  · intro hR
    refine ⟨fun i =>
      T.roundDown (walkVertex W i.1 i.2.le).1 (walkVertex W (i.1 + 1) i.2).1
        (I.walkRelaxedTime T W i.1 i.2.le), fun _ => T.roundDown_mem _ _ _, ?_, ?_, ?_⟩
    · calc T.roundDown _ _ (I.walkRelaxedTime T W 0 (Nat.zero_le _))
          ≤ I.walkRelaxedTime T W 0 (Nat.zero_le _) := T.roundDown_le _ _ _
        _ = I.edt u.2 u.1 := I.walkRelaxedTime_zero T W (Nat.zero_le _)
    · intro i hi
      calc T.roundDown _ _ (I.walkRelaxedTime T W (i + 1) hi.le)
          ≤ I.walkRelaxedTime T W (i + 1) hi.le := T.roundDown_le _ _ _
        _ = _ := I.walkRelaxedTime_succ T W i (by omega)
    · dsimp only
      have hk : W.length - 1 + 1 = W.length := by omega
      have hsucc := I.walkRelaxedTime_succ T W (W.length - 1) (by omega)
      have hv_eq : walkVertex W (W.length - 1 + 1) (by omega) = v := by
        rw [walkVertex_eq_of_eq W (by omega) le_rfl hk, walkVertex_length]
      have hrel_eq : I.walkRelaxedTime T W (W.length - 1 + 1) (by omega) =
          I.relaxedArrivalTime T W := by
        rw [I.walkRelaxedTime_eq_of_eq T W (by omega) le_rfl hk, I.walkRelaxedTime_length]
      rw [hrel_eq, hv_eq] at hsucc
      rw [hv_eq]
      simp only [isRelaxedTooLong_iff] at hR
      omega
  · rintro ⟨t, hmem, hstart, hlink, hend⟩
    have hle : ∀ (j : ℕ) (hj : j < W.length), t ⟨j, hj⟩ ≤ I.walkRelaxedTime T W j hj.le := by
      intro j
      induction j with
      | zero => intro hj; rw [I.walkRelaxedTime_zero]; exact hstart
      | succ j ih =>
        intro hj
        have hj' : j < W.length := by omega
        have h2 := T.le_roundDown (hmem ⟨j, hj'⟩) (ih hj')
        dsimp only at h2
        have h3 := hlink j hj
        have hsucc := I.walkRelaxedTime_succ T W j hj'
        omega
    have hk_lt : W.length - 1 < W.length := by omega
    have hk_eq : W.length - 1 + 1 = W.length := by omega
    have hrd := T.le_roundDown (hmem ⟨W.length - 1, hk_lt⟩) (hle (W.length - 1) hk_lt)
    dsimp only at hrd
    have hsucc := I.walkRelaxedTime_succ T W (W.length - 1) hk_lt
    have hv_eq : walkVertex W (W.length - 1 + 1) hk_lt = v := by
      rw [walkVertex_eq_of_eq W hk_lt le_rfl hk_eq, walkVertex_length]
    have hrel_eq : I.walkRelaxedTime T W (W.length - 1 + 1) hk_lt = I.relaxedArrivalTime T W := by
      rw [I.walkRelaxedTime_eq_of_eq T W hk_lt le_rfl hk_eq, I.walkRelaxedTime_length]
    rw [hrel_eq, hv_eq] at hsucc
    rw [hv_eq] at hrd
    rw [isRelaxedTooLong_iff]
    omega

/-- Any valid sequence of time points for a walk lies inside the arc intervals $I_W(i)$. -/
theorem mem_walkArcInterval_of_timePoints (I : SNDInstance V K)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hlen : 0 < W.length)
    {t : Fin W.length → ℕ}
    (hstart : t ⟨0, hlen⟩ ≤ I.edt u.2 u.1)
    (hlink : ∀ (i : ℕ) (hi : i + 1 < W.length),
      t ⟨i + 1, hi⟩ ≤
        t ⟨i, by omega⟩ +
          I.travelTime (walkVertex W i (by omega)).1 (walkVertex W (i + 1) (by omega)).1)
    (hend : I.ldt v.2 v.1 <
      (t ⟨W.length - 1, by omega⟩ +
        I.travelTime (walkVertex W (W.length - 1) (by omega)).1 v.1 : ℤ)) :
    ∀ i : Fin W.length, t i ∈ I.walkArcInterval W i.1 i.2 := by
  have hupper : ∀ (i : ℕ) (hi : i < W.length), t ⟨i, hi⟩ ≤ I.walkRealTime W i hi.le := by
    intro i
    induction i with
    | zero => intro hi; rw [I.walkRealTime_zero]; exact hstart
    | succ i ih =>
      intro hi
      have hi' : i < W.length := by omega
      have h1 := ih hi'
      have h2 := hlink i hi
      have hsucc := I.walkRealTime_succ W i hi'
      omega
  have hlower : ∀ (d : ℕ) (i : ℕ) (hi : i < W.length), i + d = W.length - 1 →
      (t ⟨W.length - 1, by omega⟩ +
        I.travelTime (walkVertex W (W.length - 1) (by omega)).1 v.1) +
        I.walkRealTime W i hi.le ≤
      t ⟨i, hi⟩ + I.walkRealTime W W.length le_rfl := by
    intro d
    induction d with
    | zero =>
      intro i hi hsum
      have hi_eq : i = W.length - 1 := by omega
      subst hi_eq
      have hk_eq : W.length - 1 + 1 = W.length := by omega
      have hsucc := I.walkRealTime_succ W (W.length - 1) hi
      have hv_eq : walkVertex W (W.length - 1 + 1) hi = v := by
        rw [walkVertex_eq_of_eq W hi le_rfl hk_eq, walkVertex_length]
      have hr_eq : I.walkRealTime W (W.length - 1 + 1) hi = I.walkRealTime W W.length le_rfl :=
        I.walkRealTime_eq_of_eq W hi le_rfl hk_eq
      rw [hr_eq, hv_eq] at hsucc
      omega
    | succ d ih =>
      intro i hi hsum
      have hi1 : i + 1 < W.length := by omega
      have h1 := ih (i + 1) hi1 (by omega)
      have h2 := hlink i hi1
      have hsucc := I.walkRealTime_succ W i hi
      omega
  intro ⟨i, hi⟩
  rw [I.mem_walkArcInterval_iff]
  refine ⟨hupper i hi, ?_⟩
  have hlow := hlower (W.length - 1 - i) i hi (by omega)
  simp only [walkTimedNode_length, lateness_apply, walkRealTime_length] at hlow ⊢
  omega

/-- Membership in the first arc interval enforces the starting bound
$t_1 \le \underline{t}(u_0)$. -/
lemma timePoint_zero_le_edt_of_mem_walkArcInterval (I : SNDInstance V K)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hlen : 0 < W.length)
    {t : ℕ} (ht : t ∈ I.walkArcInterval W 0 hlen) :
    t ≤ I.edt u.2 u.1 := by
  rw [I.mem_walkArcInterval_iff, I.walkRealTime_zero] at ht
  exact ht.1

/-- Membership in the last arc interval enforces the ending bound
$t_n + \tau(b_n) > \overline{t}(u_n)$. -/
lemma ldt_lt_timePoint_last_add_of_mem_walkArcInterval (I : SNDInstance V K)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) (hlen : 0 < W.length)
    {t : ℕ} (ht : t ∈ I.walkArcInterval W (W.length - 1) (by omega)) :
    I.ldt v.2 v.1 <
      (t + I.travelTime (walkVertex W (W.length - 1) (by omega)).1 v.1 : ℤ) := by
  rw [I.mem_walkArcInterval_iff] at ht
  have hk_lt : W.length - 1 < W.length := by omega
  have hk_eq : W.length - 1 + 1 = W.length := by omega
  have hsucc := I.walkRealTime_succ W (W.length - 1) hk_lt
  have hv_eq : walkVertex W (W.length - 1 + 1) hk_lt = v := by
    rw [walkVertex_eq_of_eq W hk_lt le_rfl hk_eq, walkVertex_length]
  have hr_eq : I.walkRealTime W (W.length - 1 + 1) hk_lt = I.realArrivalTime W := by
    rw [I.walkRealTime_eq_of_eq W hk_lt le_rfl hk_eq, I.walkRealTime_length]
  rw [hr_eq, hv_eq] at hsucc
  simp only [walkTimedNode_length, lateness_apply] at ht
  omega

/-- A walk in a digraph `D` on `V × K` bundled with its endpoints and positive length. -/
structure PosWalk (D : Digraph (V × K)) where
  /-- Starting dispatch node $u_0$. -/
  src : V × K
  /-- Ending dispatch node $u_n$. -/
  dst : V × K
  /-- Underlying walk $W$ from `src` to `dst`. -/
  walk : ArrowWalk D.AdjHom src dst
  /-- The walk contains at least one arc. -/
  length_pos : 0 < walk.length

/-- Union $I_a$ of all candidate intervals $I_W(i)$ across walks `W ∈ Ws` traversing `(a₁, a₂)`. -/
noncomputable def arcCandidateTimes (I : SNDInstance V K) {D : Digraph (V × K)}
    (Ws : Finset (PosWalk D)) (a₁ a₂ : V) : Finset ℕ := by
  classical
  exact Ws.biUnion fun W =>
    (Finset.univ : Finset (Fin W.walk.length)).biUnion fun i =>
      if (walkVertex W.walk i.1 i.2.le).1 = a₁ ∧ (walkVertex W.walk (i.1 + 1) i.2).1 = a₂ then
        I.walkArcInterval W.walk i.1 i.2
      else ∅

lemma mem_arcCandidateTimes_iff (I : SNDInstance V K) {D : Digraph (V × K)}
    (Ws : Finset (PosWalk D)) (a₁ a₂ : V) (t : ℕ) :
    t ∈ I.arcCandidateTimes Ws a₁ a₂ ↔
      ∃ W ∈ Ws, ∃ (i : ℕ) (hi : i < W.walk.length),
        (walkVertex W.walk i hi.le).1 = a₁ ∧
        (walkVertex W.walk (i + 1) hi).1 = a₂ ∧
        t ∈ I.walkArcInterval W.walk i hi := by
  classical
  simp only [arcCandidateTimes, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨W, hW, ⟨i, hi⟩, ht⟩
    split_ifs at ht with h
    · exact ⟨W, hW, i, hi, h.1, h.2, ht⟩
    · simp at ht
  · rintro ⟨W, hW, i, hi, h1, h2, ht⟩
    refine ⟨W, hW, ⟨i, hi⟩, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2⟩ h)]
    exact ht

/-- Objective $\sum_{a \in A(D)} \sum_{t \in I_a} y_{at}$ of the path-based binary IP. -/
noncomputable def pathBasedIPObjective (I : SNDInstance V K) {D : Digraph (V × K)}
    [DecidableRel I.network.Adj] (Ws : Finset (PosWalk D)) (y : V → V → ℕ → ℕ) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2),
    ∑ t ∈ I.arcCandidateTimes Ws a.1 a.2, y a.1 a.2 t

lemma pathBasedIPObjective_def (I : SNDInstance V K) {D : Digraph (V × K)}
    [DecidableRel I.network.Adj] (Ws : Finset (PosWalk D)) (y : V → V → ℕ → ℕ) :
    I.pathBasedIPObjective Ws y =
      ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2),
        ∑ t ∈ I.arcCandidateTimes Ws a.1 a.2, y a.1 a.2 t := by rfl

/-- Feasibility of a variable assignment `(x, y)` for the path-based binary IP. -/
def PathBasedIPFeasible (I : SNDInstance V K) {D : Digraph (V × K)}
    (Ws : Finset (PosWalk D)) (x : PosWalk D → ℕ → ℕ → ℕ) (y : V → V → ℕ → ℕ) : Prop :=
  (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length),
    ∑ t ∈ I.walkArcInterval W.walk i hi, x W i t = 1) ∧
  (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length), ∀ t ∈ I.walkArcInterval W.walk i hi,
    x W i t ≤ y (walkVertex W.walk i hi.le).1 (walkVertex W.walk (i + 1) hi).1 t) ∧
  (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i + 1 < W.walk.length),
    ∑ t ∈ I.walkArcInterval W.walk (i + 1) hi, t * x W (i + 1) t ≤
      (∑ t ∈ I.walkArcInterval W.walk i (by omega), t * x W i t) +
        I.travelTime (walkVertex W.walk i (by omega)).1
          (walkVertex W.walk (i + 1) (by omega)).1) ∧
  (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length), ∀ t ∈ I.walkArcInterval W.walk i hi,
    x W i t = 0 ∨ x W i t = 1) ∧
  (∀ a₁ a₂ t, t ∈ I.arcCandidateTimes Ws a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1)

lemma pathBasedIPFeasible_def (I : SNDInstance V K) {D : Digraph (V × K)}
    (Ws : Finset (PosWalk D)) (x : PosWalk D → ℕ → ℕ → ℕ) (y : V → V → ℕ → ℕ) :
    I.PathBasedIPFeasible Ws x y =
      ((∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length),
          ∑ t ∈ I.walkArcInterval W.walk i hi, x W i t = 1) ∧
        (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length), ∀ t ∈ I.walkArcInterval W.walk i hi,
          x W i t ≤ y (walkVertex W.walk i hi.le).1 (walkVertex W.walk (i + 1) hi).1 t) ∧
        (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i + 1 < W.walk.length),
          ∑ t ∈ I.walkArcInterval W.walk (i + 1) hi, t * x W (i + 1) t ≤
            (∑ t ∈ I.walkArcInterval W.walk i (by omega), t * x W i t) +
              I.travelTime (walkVertex W.walk i (by omega)).1
                (walkVertex W.walk (i + 1) (by omega)).1) ∧
        (∀ W ∈ Ws, ∀ (i : ℕ) (hi : i < W.walk.length), ∀ t ∈ I.walkArcInterval W.walk i hi,
          x W i t = 0 ∨ x W i t = 1) ∧
        (∀ a₁ a₂ t, t ∈ I.arcCandidateTimes Ws a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1)) := by rfl

private lemma exists_unique_of_sum_binary_eq_one {s : Finset ℕ} {f : ℕ → ℕ}
    (hbin : ∀ t ∈ s, f t = 0 ∨ f t = 1) (hsum : ∑ t ∈ s, f t = 1) :
    ∃ t₀ ∈ s, f t₀ = 1 ∧ (∀ t ∈ s, t ≠ t₀ → f t = 0) ∧ (∑ t ∈ s, t * f t) = t₀ := by
  have hne : ∃ t₀ ∈ s, f t₀ ≠ 0 := by
    by_contra h; push Not at h
    have h0 : ∑ t ∈ s, f t = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨t₀, ht₀, hft₀_ne⟩ := hne
  have hft₀ : f t₀ = 1 := (hbin t₀ ht₀).resolve_left hft₀_ne
  have hrest_sum : ∑ t ∈ s.erase t₀, f t = 0 := by
    have hsplit := Finset.add_sum_erase s f ht₀
    rw [hft₀, hsum] at hsplit; omega
  have hrest : ∀ t ∈ s, t ≠ t₀ → f t = 0 := fun t ht hne =>
    Finset.sum_eq_zero_iff.mp hrest_sum t (Finset.mem_erase.mpr ⟨hne, ht⟩)
  refine ⟨t₀, ht₀, hft₀, hrest, ?_⟩
  rw [← Finset.add_sum_erase s (fun t => t * f t) ht₀, hft₀, mul_one]
  have h0 : ∑ t ∈ s.erase t₀, t * f t = 0 := Finset.sum_eq_zero fun t ht => by
    rw [hrest t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht), mul_zero]
  omega

/-- A binary arc-time selection `y` encoding a discretisation `T` admits a feasible `x` for the
path-based IP if and only if every walk in `Ws` is `T`-relaxed too-long. -/
theorem pathBasedIP_feasible_iff_all_relaxedTooLong (I : SNDInstance V K)
    {D : Digraph (V × K)} (Ws : Finset (PosWalk D)) (T : TimeDiscretisation I)
    (y : V → V → ℕ → ℕ)
    (hy_bin : ∀ a₁ a₂ t, t ∈ I.arcCandidateTimes Ws a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1)
    (hy_iff : ∀ a₁ a₂ t, t ∈ I.arcCandidateTimes Ws a₁ a₂ →
      (y a₁ a₂ t = 1 ↔ t ∈ T.points a₁ a₂)) :
    (∃ x, I.PathBasedIPFeasible Ws x y) ↔ ∀ W ∈ Ws, I.IsRelaxedTooLong T W.walk := by
  classical
  constructor
  · rintro ⟨x, hchoose, hinc, hlink, hxbin, -⟩ W hW
    rw [I.isRelaxedTooLong_iff_exists_timePoints T W.walk W.length_pos]
    have huniq : ∀ i : Fin W.walk.length,
        ∃ t₀ ∈ I.walkArcInterval W.walk i.1 i.2,
          x W i.1 t₀ = 1 ∧
          (∀ t ∈ I.walkArcInterval W.walk i.1 i.2, t ≠ t₀ → x W i.1 t = 0) ∧
          (∑ t ∈ I.walkArcInterval W.walk i.1 i.2, t * x W i.1 t) = t₀ :=
      fun i => exists_unique_of_sum_binary_eq_one (hxbin W hW i.1 i.2) (hchoose W hW i.1 i.2)
    choose t ht_mem hxt _ hsum using huniq
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro i
      have hcand : t i ∈ I.arcCandidateTimes Ws
          (walkVertex W.walk i.1 i.2.le).1 (walkVertex W.walk (i.1 + 1) i.2).1 :=
        (I.mem_arcCandidateTimes_iff Ws _ _ _).mpr ⟨W, hW, i.1, i.2, rfl, rfl, ht_mem i⟩
      have hle := hinc W hW i.1 i.2 (t i) (ht_mem i)
      have hy1 :
          y (walkVertex W.walk i.1 i.2.le).1 (walkVertex W.walk (i.1 + 1) i.2).1 (t i) = 1 := by
        rcases hy_bin _ _ _ hcand with h0 | h1
        · rw [hxt i, h0] at hle; omega
        · exact h1
      exact (hy_iff _ _ _ hcand).mp hy1
    · exact I.timePoint_zero_le_edt_of_mem_walkArcInterval W.walk W.length_pos
        (ht_mem ⟨0, W.length_pos⟩)
    · intro i hi
      have hl := hlink W hW i hi
      rw [hsum ⟨i + 1, hi⟩, hsum ⟨i, by omega⟩] at hl; exact hl
    · exact I.ldt_lt_timePoint_last_add_of_mem_walkArcInterval W.walk W.length_pos
        (ht_mem ⟨W.walk.length - 1, Nat.sub_lt W.length_pos Nat.one_pos⟩)
  · intro hall
    have hex : ∀ W : PosWalk D, W ∈ Ws →
        ∃ t : Fin W.walk.length → ℕ,
          (∀ i : Fin W.walk.length,
            t i ∈ T.points (walkVertex W.walk i.1 i.2.le).1 (walkVertex W.walk (i.1 + 1) i.2).1) ∧
          (∀ i : Fin W.walk.length, t i ∈ I.walkArcInterval W.walk i.1 i.2) ∧
          (∀ (i : ℕ) (hi : i + 1 < W.walk.length),
            t ⟨i + 1, hi⟩ ≤
              t ⟨i, by omega⟩ +
                I.travelTime (walkVertex W.walk i (by omega)).1
                  (walkVertex W.walk (i + 1) (by omega)).1) := by
      intro W hW
      obtain ⟨t, hmem, hstart, hlink, hend⟩ :=
        (I.isRelaxedTooLong_iff_exists_timePoints T W.walk W.length_pos).mp (hall W hW)
      exact ⟨t, hmem, I.mem_walkArcInterval_of_timePoints W.walk W.length_pos hstart hlink hend,
        hlink⟩
    choose t ht_pts ht_int ht_link using hex
    let x : PosWalk D → ℕ → ℕ → ℕ := fun W i s =>
      if hW : W ∈ Ws then
        if hi : i < W.walk.length then
          if s = t W hW ⟨i, hi⟩ then 1 else 0
        else 0
      else 0
    refine ⟨x, ?_, ?_, ?_, ?_, hy_bin⟩
    · intro W hW i hi
      have hcongr : ∀ s ∈ I.walkArcInterval W.walk i hi,
          x W i s = if s = t W hW ⟨i, hi⟩ then 1 else 0 := fun s _ => by simp [x, hW, hi]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp [ht_int W hW ⟨i, hi⟩]
    · intro W hW i hi s hs
      simp only [x, hW, hi, ↓reduceDIte]
      split_ifs with hst
      · subst hst
        have hcand : t W hW ⟨i, hi⟩ ∈ I.arcCandidateTimes Ws
            (walkVertex W.walk i hi.le).1 (walkVertex W.walk (i + 1) hi).1 :=
          (I.mem_arcCandidateTimes_iff Ws _ _ _).mpr ⟨W, hW, i, hi, rfl, rfl, hs⟩
        rw [(hy_iff _ _ _ hcand).mpr (ht_pts W hW ⟨i, hi⟩)]
      · exact Nat.zero_le _
    · intro W hW i hi
      have hsum_eq : ∀ (j : ℕ) (hj : j < W.walk.length),
          ∑ s ∈ I.walkArcInterval W.walk j hj, s * x W j s = t W hW ⟨j, hj⟩ := by
        intro j hj
        have hcongr : ∀ s ∈ I.walkArcInterval W.walk j hj,
            s * x W j s = if s = t W hW ⟨j, hj⟩ then s else 0 := fun s _ => by
          simp only [x, hW, hj, ↓reduceDIte]; split_ifs <;> simp
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [ht_int W hW ⟨j, hj⟩]
      rw [hsum_eq (i + 1) hi, hsum_eq i (by omega)]
      exact ht_link W hW i hi
    · intro W hW i hi s _
      simp only [x, hW, hi, ↓reduceDIte]; split_ifs <;> simp

/-- If the discretisation contains the real arrival time at the tail of every arc along `W`, then
the relaxed arrival time equals the real arrival time. -/
theorem relaxedArrivalTime_eq_realArrivalTime_of_mem (I : SNDInstance V K)
    (T : TimeDiscretisation I) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v)
    (hmem : ∀ i (hi : i < W.length),
      I.walkRealTime W i hi.le ∈
        T.points (walkVertex W i hi.le).1 (walkVertex W (i + 1) hi).1) :
    I.relaxedArrivalTime T W = I.realArrivalTime W := by
  have heq : ∀ (k : ℕ) (hk : k ≤ W.length),
      I.walkRelaxedTime T W k hk = I.walkRealTime W k hk := by
    intro k
    induction k with
    | zero => intro hk; rw [I.walkRelaxedTime_zero, I.walkRealTime_zero]
    | succ k ih =>
      intro hk
      have hk' : k < W.length := hk
      rw [I.walkRelaxedTime_succ T W k hk', ih hk'.le, T.roundDown_eq_self (hmem k hk'),
        I.walkRealTime_succ W k hk']
  simpa only [I.walkRelaxedTime_length, I.walkRealTime_length] using heq W.length le_rfl

/-- If a too-long path `W` has its real arrival times in `T` on every arc, then `W` is
`T`-relaxed too-long. -/
theorem isRelaxedTooLong_of_realArrivalTime_mem (I : SNDInstance V K)
    (T : TimeDiscretisation I) {D : Digraph (V × K)}
    {u v : V × K} {W : ArrowWalk D.AdjHom u v}
    (hTL : I.IsTooLong W)
    (hmem : ∀ i (hi : i < W.length),
      I.walkRealTime W i hi.le ∈
        T.points (walkVertex W i hi.le).1 (walkVertex W (i + 1) hi).1) :
    I.IsRelaxedTooLong T W := by
  rw [I.isRelaxedTooLong_iff, I.relaxedArrivalTime_eq_realArrivalTime_of_mem T W hmem]
  exact (I.isTooLong_iff W).mp hTL

end SNDInstance

end Papers.arxiv_2609_39269
