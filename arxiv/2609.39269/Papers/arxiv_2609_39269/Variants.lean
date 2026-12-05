module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.BasicCharacterisations
public import Papers.arxiv_2609_39269.MinimalTooLong

/-!
# Framework Variants: Too-Long$^*$ Criteria and Significant Time Points

This module formalizes Sections 5.1 and 5.3 of `sections/variants.tex` under standard Lean axioms
only:

- **Section 5.1 (Alternative ($\mathcal{T}$-relaxed) too-long$^*$ criteria)**:
  `SNDInstance.arcStartEdt`, `SNDInstance.arcEndLdt`, `SNDInstance.IsTooLongStar`,
  `SNDInstance.relaxedArrivalTimeStar`, `SNDInstance.IsRelaxedTooLongStar`, monotonicity from
  standard (relaxed) too-long walks, characterisations of implementability and
  $\mathcal{T}$-representability via (relaxed) too-long$^*$ walks, and elimination of
  $\mathcal{T}$-relaxed too-long$^*$ walks.
- **Section 5.3 (Initial discretisation and significant time points)**:
  `SNDInstance.significant_time_points` (Shu et al., Theorem 1), single-arc elimination,
  `SNDInstance.significantInterval`, `SNDInstance.significantIntervals`,
  `repositionInterval`, and hitting-set repositioning invariance.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

/-! ### Private Walk-Vertex Congruence Helpers -/

section WalkVertexHelpers

variable {α : Type*} {D : Digraph α}

private lemma walkVertex_cons_of_le {u t x : α} (p : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x)
    {i : ℕ} (hi : i ≤ p.length) (hi' : i ≤ (p.cons e).length) :
    walkVertex (p.cons e) i hi' = walkVertex p i hi := by
  rw [walkVertex_def, walkVertex_def, walkSplit_cons_of_le p e hi hi']

private lemma walkVertex_cons_pred {u t x : α} (p : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) :
    walkVertex (p.cons e) ((p.cons e).length - 1) (Nat.sub_le _ _) = t := by
  have hlen : (p.cons e).length - 1 = p.length := by
    change p.length + 1 - 1 = p.length; omega
  rw [walkVertex_eq_of_eq (p.cons e) (Nat.sub_le _ _) (by change p.length ≤ p.length + 1; omega)
    hlen, walkVertex_cons_of_le p e le_rfl (by change p.length ≤ p.length + 1; omega),
    walkVertex_length]

private lemma arrowWalk_vertices_length {u w : α} (W : ArrowWalk D.AdjHom u w) :
    W.vertices.length = W.length + 1 := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction W with
  | nil => simp
  | cons p e ih =>
    change (ArrowWalk.cons p e).vertices.length = (ArrowWalk.cons p e).length + 1
    rw [ArrowWalk.vertices_cons, List.length_concat, ih]
    rfl

private lemma walkVertex_eq_getElem_vertices {u w : α} (W : ArrowWalk D.AdjHom u w)
    (i : ℕ) (hi : i ≤ W.length) :
    walkVertex W i hi = W.vertices[i]'(by rw [arrowWalk_vertices_length]; omega) := by
  let s := walkSplit W i hi
  have hcomp : s.pref.comp s.suff = W := s.comp_eq
  have hplen : s.pref.vertices.length = i + 1 := by
    rw [arrowWalk_vertices_length, s.pref_length]
  have hdrop : s.pref.vertices.dropLast.length = i := by
    rw [List.length_dropLast, hplen]; omega
  have hvs : W.vertices = s.pref.vertices.dropLast ++ s.suff.vertices :=
    (congrArg ArrowWalk.vertices hcomp).symm.trans (ArrowWalk.vertices_comp s.pref s.suff)
  have hsuff_len : 0 < s.suff.vertices.length := by
    rw [arrowWalk_vertices_length]; omega
  have hsuff0 : s.suff.vertices[0]'hsuff_len = s.mid := by
    have hhead : s.suff.vertices.head? = some s.mid := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_getElem hsuff_len] at hhead
    exact Option.some.inj hhead
  have hget : W.vertices[i]'(by rw [arrowWalk_vertices_length]; omega) = s.mid := by
    have hi' : i < (s.pref.vertices.dropLast ++ s.suff.vertices).length := by
      rw [← hvs, arrowWalk_vertices_length]; omega
    have happ := List.length_append (as := s.pref.vertices.dropLast) (bs := s.suff.vertices)
    calc W.vertices[i]'(by rw [arrowWalk_vertices_length]; omega)
        = (s.pref.vertices.dropLast ++ s.suff.vertices)[i]'hi' := by
          simp only [hvs]
      _ = s.suff.vertices[i - s.pref.vertices.dropLast.length]'(by omega) :=
          List.getElem_append_right (by omega)
      _ = s.suff.vertices[0]'hsuff_len := by
          congr 1; omega
      _ = s.mid := hsuff0
  rw [walkVertex_def]
  exact hget.symm

private lemma walkVertex_eq_of_vertices_eq {D₁ D₂ : Digraph α} {u₁ w₁ u₂ w₂ : α}
    {W₁ : ArrowWalk D₁.AdjHom u₁ w₁} {W₂ : ArrowWalk D₂.AdjHom u₂ w₂}
    (hv : W₁.vertices = W₂.vertices) (i : ℕ) (hi₁ : i ≤ W₁.length) (hi₂ : i ≤ W₂.length) :
    walkVertex W₁ i hi₁ = walkVertex W₂ i hi₂ := by
  rw [walkVertex_eq_getElem_vertices W₁ i hi₁, walkVertex_eq_getElem_vertices W₂ i hi₂]
  simp only [hv]

end WalkVertexHelpers

/-! ### Section 5.1: Alternative ($\mathcal{T}$-Relaxed) Too-Long$^*$ Criteria -/

section TooLongStar

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

namespace SNDInstance

/-- Arc earliest dispatch time
$\underline{t}(uu') = \max\{\underline{t}_k(v), \underline{t}_{k'}(v)\}$ for $u = (v, k)$ and
$u' = (v', k')$ (`sections/variants.tex:13`). -/
noncomputable def arcStartEdt (I : SNDInstance V K) (u u' : V × K) : ℕ :=
  max (I.edt u.2 u.1) (I.edt u'.2 u.1)

@[simp]
lemma arcStartEdt_apply (I : SNDInstance V K) (u u' : V × K) :
    I.arcStartEdt u u' = max (I.edt u.2 u.1) (I.edt u'.2 u.1) := by rfl

/-- Arc latest dispatch time $\overline{t}(uu') = \min\{\overline{t}_k(v'), \overline{t}_{k'}(v')\}$
for $u = (v, k)$ and $u' = (v', k')$ (`sections/variants.tex:15`). -/
noncomputable def arcEndLdt (I : SNDInstance V K) (u u' : V × K) : ℤ :=
  min (I.ldt u.2 u'.1) (I.ldt u'.2 u'.1)

@[simp]
lemma arcEndLdt_apply (I : SNDInstance V K) (u u' : V × K) :
    I.arcEndLdt u u' = min (I.ldt u.2 u'.1) (I.ldt u'.2 u'.1) := by rfl

/-- A non-trivial walk $W = u_0 \dots u_n$ is *too-long$^*$* if
$\underline{t}(u_0 u_1) + \tau(W) > \overline{t}(u_{n-1} u_n)$ (`sections/variants.tex:18`). -/
def IsTooLongStar (I : SNDInstance V K) {D : Digraph (V × K)}
    {u w : V × K} (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) : Prop :=
  I.arcEndLdt (walkVertex W (W.length - 1) (Nat.sub_le _ _)) w <
    (I.arcStartEdt u (walkVertex W 1 hpos) + I.walkDuration W : ℤ)

@[simp]
lemma isTooLongStar_iff (I : SNDInstance V K) {D : Digraph (V × K)}
    {u w : V × K} (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) :
    I.IsTooLongStar W hpos ↔
      I.arcEndLdt (walkVertex W (W.length - 1) (Nat.sub_le _ _)) w <
        (I.arcStartEdt u (walkVertex W 1 hpos) + I.walkDuration W : ℤ) := by rfl

/-- Relaxed arrival time $\pi'_W(n)$ starting from $\pi'_0 = \underline{t}(u_0 u_1)$
(`sections/variants.tex:20`). -/
noncomputable def relaxedArrivalTimeStar (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u w : V × K}
    (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) : ℕ :=
  I.relaxedArrivalTimeFrom T (I.arcStartEdt u (walkVertex W 1 hpos)) W

lemma relaxedArrivalTimeStar_def (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u w : V × K}
    (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) :
    I.relaxedArrivalTimeStar T W hpos =
      I.relaxedArrivalTimeFrom T (I.arcStartEdt u (walkVertex W 1 hpos)) W := by rfl

/-- A non-trivial walk $W = u_0 \dots u_n$ is *$\mathcal{T}$-relaxed too-long$^*$* if
$\pi'_W(n) > \overline{t}(u_{n-1} u_n)$ (`sections/variants.tex:20`). -/
def IsRelaxedTooLongStar (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u w : V × K}
    (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) : Prop :=
  I.arcEndLdt (walkVertex W (W.length - 1) (Nat.sub_le _ _)) w <
    (I.relaxedArrivalTimeStar T W hpos : ℤ)

@[simp]
lemma isRelaxedTooLongStar_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u w : V × K}
    (W : ArrowWalk D.AdjHom u w) (hpos : 0 < W.length) :
    I.IsRelaxedTooLongStar T W hpos ↔
      I.arcEndLdt (walkVertex W (W.length - 1) (Nat.sub_le _ _)) w <
        (I.relaxedArrivalTimeStar T W hpos : ℤ) := by rfl

/-- Every non-trivial too-long walk is too-long$^*$ (`sections/variants.tex:47`). -/
theorem IsTooLong.isTooLongStar {I : SNDInstance V K} {D : Digraph (V × K)}
    {u w : V × K} {W : ArrowWalk D.AdjHom u w}
    (h : I.IsTooLong W) (hpos : 0 < W.length) : I.IsTooLongStar W hpos := by
  rw [isTooLong_iff, I.realArrivalTime_eq_edt_add_walkDuration] at h
  rw [isTooLongStar_iff, arcStartEdt_apply, arcEndLdt_apply]
  have h1 : I.edt u.2 u.1 ≤ max (I.edt u.2 u.1) (I.edt (walkVertex W 1 hpos).2 u.1) :=
    le_max_left _ _
  have h2 : min (I.ldt (walkVertex W (W.length - 1) (Nat.sub_le _ _)).2 w.1) (I.ldt w.2 w.1) ≤
      I.ldt w.2 w.1 := min_le_right _ _
  omega

/-- Every non-trivial $\mathcal{T}$-relaxed too-long walk is $\mathcal{T}$-relaxed too-long$^*$
(`sections/variants.tex:47`). -/
theorem IsRelaxedTooLong.isRelaxedTooLongStar {I : SNDInstance V K} {T : TimeDiscretisation I}
    {D : Digraph (V × K)} {u w : V × K} {W : ArrowWalk D.AdjHom u w}
    (h : I.IsRelaxedTooLong T W) (hpos : 0 < W.length) :
    I.IsRelaxedTooLongStar T W hpos := by
  rw [isRelaxedTooLong_iff, ← I.relaxedArrivalTimeFrom_eq_relaxedArrivalTime T W] at h
  rw [isRelaxedTooLongStar_iff, relaxedArrivalTimeStar_def, arcEndLdt_apply]
  have h1 : I.edt u.2 u.1 ≤ I.arcStartEdt u (walkVertex W 1 hpos) := le_max_left _ _
  have hmono := I.relaxedArrivalTimeFrom_mono T h1 W
  have h2 : min (I.ldt (walkVertex W (W.length - 1) (Nat.sub_le _ _)).2 w.1) (I.ldt w.2 w.1) ≤
      I.ldt w.2 w.1 := min_le_right _ _
  omega

/-- Every $\mathcal{T}$-relaxed too-long$^*$ walk is too-long$^*$. -/
theorem IsRelaxedTooLongStar.isTooLongStar {I : SNDInstance V K} {T : TimeDiscretisation I}
    {D : Digraph (V × K)} {u w : V × K} {W : ArrowWalk D.AdjHom u w} {hpos : 0 < W.length}
    (h : I.IsRelaxedTooLongStar T W hpos) : I.IsTooLongStar W hpos := by
  rw [isRelaxedTooLongStar_iff, relaxedArrivalTimeStar_def] at h
  rw [isTooLongStar_iff]
  have hle := I.relaxedArrivalTimeFrom_le_add_walkDuration T
    (I.arcStartEdt u (walkVertex W 1 hpos)) W
  omega

private def relaxedArrivalTimeFromRev (I : SNDInstance V K) (T : TimeDiscretisation I)
    (t₀ : ℕ) : List (V × K) → ℕ
  | [] => t₀
  | [_] => t₀
  | x :: t :: rest =>
      T.roundDown t.1 x.1 (relaxedArrivalTimeFromRev I T t₀ (t :: rest)) + I.travelTime t.1 x.1

private lemma relaxedArrivalTimeFrom_eq_rev (I : SNDInstance V K) (T : TimeDiscretisation I)
    (t₀ : ℕ) {D : Digraph (V × K)} {u w : V × K} (W : ArrowWalk D.AdjHom u w) :
    I.relaxedArrivalTimeFrom T t₀ W = relaxedArrivalTimeFromRev I T t₀ W.vertices.reverse := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction W with
  | nil => simp [relaxedArrivalTimeFromRev]
  | cons p e ih =>
    change I.relaxedArrivalTimeFrom T t₀ (ArrowWalk.cons p e) =
      relaxedArrivalTimeFromRev I T t₀ (ArrowWalk.cons p e).vertices.reverse
    rw [relaxedArrivalTimeFrom_cons, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ArrowWalk.reverse_vertices p]
    rfl

private lemma relaxedArrivalTimeFrom_eq_of_vertices_eq (I : SNDInstance V K)
    (T : TimeDiscretisation I) (t₀ : ℕ) {D₁ D₂ : Digraph (V × K)} {u₁ w₁ u₂ w₂ : V × K}
    {W₁ : ArrowWalk D₁.AdjHom u₁ w₁} {W₂ : ArrowWalk D₂.AdjHom u₂ w₂}
    (hv : W₁.vertices = W₂.vertices) :
    I.relaxedArrivalTimeFrom T t₀ W₁ = I.relaxedArrivalTimeFrom T t₀ W₂ := by
  rw [relaxedArrivalTimeFrom_eq_rev I T t₀ W₁, relaxedArrivalTimeFrom_eq_rev I T t₀ W₂, hv]

end SNDInstance

namespace SNDSolution

private lemma arcStartEdt_add_walkDuration_le_cons {I : SNDInstance V K} {S : SNDSolution I}
    {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t) {u : V × K} :
    ∀ {y : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u y) {x : V × K}
      (e : S.dispatchGraph.AdjHom y x) {c : Consolidation V K},
      c ∈ S.consolidations → c.src = y.1 → c.dst = x.1 →
      y.2 ∈ c.commodities → x.2 ∈ c.commodities →
      I.arcStartEdt u (walkVertex (p.cons e) 1 (Nat.succ_pos _)) + I.walkDuration (p.cons e) ≤
        t c + I.travelTime y.1 x.1 := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  intro y p
  induction p with
  | nil =>
    intro x e c hc hsrc hdst hy hx
    have hv1 : walkVertex ((ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u).cons e) 1
        (Nat.succ_pos _) = x := walkVertex_length _ le_rfl
    rw [hv1, SNDInstance.walkDuration_cons, SNDInstance.walkDuration_nil, Nat.zero_add,
      SNDInstance.arcStartEdt_apply]
    have h1 := ((SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp
      (ht.mem_dispatchInterval hc hy)).1
    have h2 := ((SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp
      (ht.mem_dispatchInterval hc hx)).1
    rw [hsrc] at h1 h2
    have hmax : max (I.edt u.2 u.1) (I.edt x.2 u.1) ≤ t c := max_le h1 h2
    omega
  | cons q e' ih =>
    rename_i z y'
    intro x e c hc hsrc hdst hy hx
    obtain ⟨c', hc', hsrc', hdst', hz', hy'⟩ := (dispatchGraph_adj_iff S z y').mp e'.down
    have hih := ih e' hc' hsrc' hdst' hz' hy'
    have hq_pos : 1 ≤ (ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e').length :=
      Nat.succ_le_succ (Nat.zero_le _)
    have hv1 : walkVertex ((ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e').cons e) 1
        (Nat.succ_pos _) =
        walkVertex (ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e') 1 hq_pos :=
      walkVertex_cons_of_le (ArrowWalk.cons q e') e hq_pos (Nat.succ_pos _)
    rw [hv1]
    change I.arcStartEdt u _ +
      I.walkDuration ((ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e').cons e) ≤ _
    rw [SNDInstance.walkDuration_cons]
    rw [isImplementableWith_def] at ht
    have hlink := ht.2.1 c' hc' c hc y'.2 hy' hy (hdst'.trans hsrc.symm)
    rw [hsrc', hdst'] at hlink
    omega

/-- Forward direction of the too-long$^*$ implementability characterisation: if $S$ is
implementable, then $D_S$ contains no too-long$^*$ walk (`sections/variants.tex:48`). -/
theorem IsImplementable.no_tooLongStar {I : SNDInstance V K} {S : SNDSolution I}
    (h : S.IsImplementable) ⦃u w : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u w)
    (hpos : 0 < W.length) : ¬ I.IsTooLongStar W hpos := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  cases W with
  | nil => simp at hpos
  | cons p e =>
    rename_i y
    rw [isImplementable_iff] at h
    obtain ⟨t, ht⟩ := h
    obtain ⟨c, hc, hsrc, hdst, hy, hw⟩ := (dispatchGraph_adj_iff S y w).mp e.down
    have hle := arcStartEdt_add_walkDuration_le_cons ht p e hc hsrc hdst hy hw
    have hmy := ((SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp
      (ht.mem_dispatchInterval hc hy)).2
    have hmw := ((SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp
      (ht.mem_dispatchInterval hc hw)).2
    rw [hsrc, hdst] at hmy hmw
    change ¬ I.IsTooLongStar (ArrowWalk.cons p e) hpos
    rw [SNDInstance.isTooLongStar_iff, walkVertex_cons_pred p e, SNDInstance.arcEndLdt_apply]
    have hmin : (t c + I.travelTime y.1 w.1 : ℤ) ≤ min (I.ldt y.2 w.1) (I.ldt w.2 w.1) :=
      le_min (by omega) (by omega)
    omega

/-- Characterisation of implementability via too-long$^*$ walks (`sections/variants.tex:48`):
assuming no single-node too-long paths, $S$ is implementable iff $D_S$ has no too-long$^*$
walk. -/
theorem isImplementable_iff_no_tooLongStar {I : SNDInstance V K} {S : SNDSolution I}
    (hns : S.NoSingleNodeTooLong) :
    S.IsImplementable ↔
      ∀ ⦃u w : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u w) (hpos : 0 < W.length),
        ¬ I.IsTooLongStar W hpos := by
  constructor
  · exact IsImplementable.no_tooLongStar
  · intro hno
    rw [S.isImplementable_iff_no_tooLong]
    intro u w W hW htl
    by_cases hlen : W.length = 0
    · cases W with
      | nil =>
        rw [isDispatchWalk_iff] at hW
        have hle := (noSingleNodeTooLong_iff S).mp hns u hW
        rw [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_nil] at htl
        omega
      | cons _ _ => simp at hlen
    · exact hno W (Nat.pos_of_ne_zero hlen) (htl.isTooLongStar (Nat.pos_of_ne_zero hlen))

private lemma relaxedArrivalTimeFrom_arcStart_le_upper_pred {I : SNDInstance V K}
    {S : SNDSolution I} {T : TimeDiscretisation I} {hf : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsRepresentableWith T hf) {u : V × K} :
    ∀ {y : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u y) {x : V × K}
      (e : S.dispatchGraph.AdjHom y x) {c : Consolidation V K},
      c ∈ S.consolidations → c.src = y.1 → c.dst = x.1 →
      y.2 ∈ c.commodities → x.2 ∈ c.commodities →
      I.relaxedArrivalTimeFrom T
        (I.arcStartEdt u (walkVertex (p.cons e) 1 (Nat.succ_pos _))) p ≤ (hf c).2 - 1 := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  rw [isRepresentableWith_def] at hrep
  obtain ⟨hInt, hMem, hLink⟩ := hrep
  intro y p
  induction p with
  | nil =>
    intro x e c hc hsrc hdst hy hx
    have hv1 : walkVertex ((ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u).cons e) 1
        (Nat.succ_pos _) = x := walkVertex_length _ le_rfl
    rw [hv1, SNDInstance.relaxedArrivalTimeFrom_nil, SNDInstance.arcStartEdt_apply]
    obtain ⟨t₁, ht₁, -, hhi₁⟩ := hMem c hc u.2 hy
    obtain ⟨t₂, ht₂, -, hhi₂⟩ := hMem c hc x.2 hx
    rw [SNDInstance.mem_dispatchInterval_iff, hsrc] at ht₁ ht₂
    exact max_le (by omega) (by omega)
  | cons q e' ih =>
    rename_i z y'
    intro x e c hc hsrc hdst hy hx
    obtain ⟨c', hc', hsrc', hdst', hz', hy'⟩ := (dispatchGraph_adj_iff S z y').mp e'.down
    have hih := ih e' hc' hsrc' hdst' hz' hy'
    have hq_pos : 1 ≤ (ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e').length :=
      Nat.succ_le_succ (Nat.zero_le _)
    have hv1 : walkVertex ((ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e').cons e) 1
        (Nat.succ_pos _) =
        walkVertex (ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e') 1 hq_pos :=
      walkVertex_cons_of_le (ArrowWalk.cons q e') e hq_pos (Nat.succ_pos _)
    rw [hv1]
    change I.relaxedArrivalTimeFrom T _ (ArrowWalk.cons q e') ≤ (hf c).2 - 1
    rw [SNDInstance.relaxedArrivalTimeFrom_cons]
    have hIc' := hInt c' hc'
    rw [hsrc', hdst'] at hIc'
    have hrd : T.roundDown z.1 y'.1
        (I.relaxedArrivalTimeFrom T
          (I.arcStartEdt u
            (walkVertex (ArrowWalk.cons (Q := S.dispatchGraph.AdjHom) q e') 1 hq_pos)) q) ≤
        (hf c').1 :=
      (T.roundDown_mono z.1 y'.1 hih).trans_eq (T.roundDown_pred_eq_of_isInterval hIc')
    have hlk := hLink c' hc' c hc y'.2 hy' hy (hdst'.trans hsrc.symm)
    rw [hsrc', hdst'] at hlk
    omega

/-- Forward direction of the $\mathcal{T}$-relaxed too-long$^*$ representability characterisation:
if $S$ is $\mathcal{T}$-representable, then $D_S$ contains no $\mathcal{T}$-relaxed too-long$^*$
walk (`sections/variants.tex:48`). -/
theorem IsRepresentable.no_relaxedTooLongStar {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} (h : S.IsRepresentable T)
    ⦃u w : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u w) (hpos : 0 < W.length) :
    ¬ I.IsRelaxedTooLongStar T W hpos := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  cases W with
  | nil => simp at hpos
  | cons p e =>
    rename_i y
    rw [isRepresentable_iff] at h
    obtain ⟨hf, hrep⟩ := h
    obtain ⟨c, hc, hsrc, hdst, hy, hw⟩ := (dispatchGraph_adj_iff S y w).mp e.down
    have hle := relaxedArrivalTimeFrom_arcStart_le_upper_pred hrep p e hc hsrc hdst hy hw
    rw [isRepresentableWith_def] at hrep
    have hIc := hrep.1 c hc
    rw [hsrc, hdst] at hIc
    have hrd : T.roundDown y.1 w.1
        (I.relaxedArrivalTimeFrom T
          (I.arcStartEdt u (walkVertex (ArrowWalk.cons p e) 1 (Nat.succ_pos _))) p) ≤
        (hf c).1 :=
      (T.roundDown_mono y.1 w.1 hle).trans_eq (T.roundDown_pred_eq_of_isInterval hIc)
    obtain ⟨t₁, ht₁, hlo₁, -⟩ := hrep.2.1 c hc y.2 hy
    obtain ⟨t₂, ht₂, hlo₂, -⟩ := hrep.2.1 c hc w.2 hw
    rw [SNDInstance.mem_dispatchInterval_iff, hsrc, hdst] at ht₁ ht₂
    change ¬ I.IsRelaxedTooLongStar T (ArrowWalk.cons p e) hpos
    rw [SNDInstance.isRelaxedTooLongStar_iff, SNDInstance.relaxedArrivalTimeStar_def,
      SNDInstance.relaxedArrivalTimeFrom_cons, walkVertex_cons_pred p e,
      SNDInstance.arcEndLdt_apply]
    have hmin : ((hf c).1 + I.travelTime y.1 w.1 : ℤ) ≤ min (I.ldt y.2 w.1) (I.ldt w.2 w.1) :=
      le_min (by omega) (by omega)
    omega

/-- Characterisation of $\mathcal{T}$-representability via $\mathcal{T}$-relaxed too-long$^*$
walks (`sections/variants.tex:48`): assuming `S.HasValidArcs` and `S.NoSingleNodeTooLong`,
$S$ is $\mathcal{T}$-representable iff $D_S$ has no $\mathcal{T}$-relaxed too-long$^*$ walk. -/
theorem isRepresentable_iff_no_relaxedTooLongStar_of_hasValidArcs {I : SNDInstance V K}
    {S : SNDSolution I} (hValid : S.HasValidArcs) (hns : S.NoSingleNodeTooLong)
    (T : TimeDiscretisation I) :
    S.IsRepresentable T ↔
      ∀ ⦃u w : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u w) (hpos : 0 < W.length),
        ¬ I.IsRelaxedTooLongStar T W hpos := by
  constructor
  · exact IsRepresentable.no_relaxedTooLongStar
  · intro hno
    rw [S.isRepresentable_iff_no_relaxedTooLong_of_hasValidArcs hValid T]
    intro u w W hW hrtl
    by_cases hlen : W.length = 0
    · cases W with
      | nil =>
        rw [isDispatchWalk_iff] at hW
        have hle := (noSingleNodeTooLong_iff S).mp hns u hW
        rw [SNDInstance.isRelaxedTooLong_iff, SNDInstance.relaxedArrivalTime_nil] at hrtl
        omega
      | cons _ _ => simp at hlen
    · exact hno W (Nat.pos_of_ne_zero hlen) (hrtl.isRelaxedTooLongStar (Nat.pos_of_ne_zero hlen))

end SNDSolution

namespace SNDInstance

/-- Every $\mathcal{T}$-relaxed too-long$^*$ walk is eliminated by $\mathcal{T}$
(`sections/variants.tex:48`). -/
theorem isEliminated_of_isRelaxedTooLongStar {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} {u w : V × K}
    {W : ArrowWalk S.dispatchGraph.AdjHom u w} {hpos : 0 < W.length}
    (hW : I.IsRelaxedTooLongStar T W hpos) : I.IsEliminated T W.vertices := by
  rw [isEliminated_iff]
  intro S' hrep hApp
  rw [appearsIn_iff] at hApp
  obtain ⟨-, -, hchain⟩ := hApp
  have hhead : W.vertices.head? = some u := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
  have hlast : W.vertices.getLast? = some w := ArrowWalk.vertices_getLast? W
  let W' : ArrowWalk S'.dispatchGraph.AdjHom u w :=
    (Digraph.arrowWalkEquiv S'.dispatchGraph u w).symm ⟨W.vertices, hchain, hhead, hlast⟩
  have hW'v : W'.vertices = W.vertices :=
    Digraph.vertices_arrowWalkEquiv_symm_apply ⟨W.vertices, hchain, hhead, hlast⟩
  have hlen_eq : W'.length = W.length := by
    have h1 := arrowWalk_vertices_length W'
    have h2 := arrowWalk_vertices_length W
    rw [hW'v] at h1
    omega
  have hpos' : 0 < W'.length := hlen_eq ▸ hpos
  have hnot := hrep.no_relaxedTooLongStar W' hpos'
  have hv1 : walkVertex W' 1 hpos' = walkVertex W 1 hpos :=
    walkVertex_eq_of_vertices_eq hW'v 1 hpos' hpos
  have hvlast : walkVertex W' (W'.length - 1) (Nat.sub_le _ _) =
      walkVertex W (W.length - 1) (Nat.sub_le _ _) := by
    have hle' : W.length - 1 ≤ W'.length := by omega
    have heq := walkVertex_eq_of_vertices_eq hW'v (W.length - 1) hle' (Nat.sub_le _ _)
    rw [walkVertex_eq_of_eq W' (Nat.sub_le _ _) hle' (by omega), heq]
  have hrat : I.relaxedArrivalTimeStar T W' hpos' = I.relaxedArrivalTimeStar T W hpos := by
    rw [relaxedArrivalTimeStar_def, relaxedArrivalTimeStar_def, hv1]
    exact relaxedArrivalTimeFrom_eq_of_vertices_eq I T _ hW'v
  rw [isRelaxedTooLongStar_iff, hvlast, hrat] at hnot
  rw [isRelaxedTooLongStar_iff] at hW
  exact hnot hW

end SNDInstance

end TooLongStar

/-! ### Section 5.3: Initial Discretisation and Significant Time Points -/

section SignificantTimePoints

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

namespace SNDInstance

/-- Significant time-point interval $(\overline{t}_{k_1}(v) - \tau(uv), \underline{t}_{k_2}(u)]
\cap \mathbb{N}$ for an ordered commodity pair $(k_1, k_2)$ on arc $(u, v)$
(`sections/variants.tex:86,91`). -/
def significantInterval (I : SNDInstance V K) (u w : V) (k₁ k₂ : K) : Set ℕ :=
  {t : ℕ | I.ldt k₁ w - (I.travelTime u w : ℤ) < (t : ℤ) ∧ t ≤ I.edt k₂ u}

@[simp]
lemma mem_significantInterval_iff (I : SNDInstance V K) (u w : V) (k₁ k₂ : K) (t : ℕ) :
    t ∈ I.significantInterval u w k₁ k₂ ↔
      I.ldt k₁ w - (I.travelTime u w : ℤ) < (t : ℤ) ∧ t ≤ I.edt k₂ u := by rfl

/-- Family $\mathcal{I}_{uv}$ of significant intervals on arc $(u, v)$
(`sections/variants.tex:91`). -/
def significantIntervals (I : SNDInstance V K) (u w : V) : Set (Set ℕ) :=
  {J : Set ℕ |
    ∃ k₁ ∈ I.feasibleCommodities u w, ∃ k₂ ∈ I.feasibleCommodities u w,
      I.ldt k₁ w < (I.edt k₂ u + I.travelTime u w : ℤ) ∧
      J = I.significantInterval u w k₁ k₂}

@[simp]
lemma mem_significantIntervals_iff (I : SNDInstance V K) (u w : V) (J : Set ℕ) :
    J ∈ I.significantIntervals u w ↔
      ∃ k₁ ∈ I.feasibleCommodities u w, ∃ k₂ ∈ I.feasibleCommodities u w,
        I.ldt k₁ w < (I.edt k₂ u + I.travelTime u w : ℤ) ∧
        J = I.significantInterval u w k₁ k₂ := by rfl

/-- Core separation lemma: if $\mathcal{T}_{uv}$ contains a point in
$(\overline{t}_{k_1}(v) - \tau(uv), \underline{t}_{k_2}(u)]$, then $k_1$ and $k_2$ cannot be
consolidated on $(u, v)$ in any $\mathcal{T}$-representable solution. -/
theorem not_consolidated_of_mem_significantInterval (I : SNDInstance V K)
    {u w : V} {k₁ k₂ : K} {T : TimeDiscretisation I}
    (ht : ∃ t ∈ T.points u w, t ∈ I.significantInterval u w k₁ k₂)
    (S : SNDSolution I) (hrep : S.IsRepresentable T) :
    ∀ c ∈ S.consolidations, c.src = u → c.dst = w →
      ¬ (k₁ ∈ c.commodities ∧ k₂ ∈ c.commodities) := by
  obtain ⟨t, ht_mem, ht_int⟩ := ht
  rw [mem_significantInterval_iff] at ht_int
  rw [SNDSolution.isRepresentable_iff] at hrep
  obtain ⟨hf, hrep⟩ := hrep
  rw [SNDSolution.isRepresentableWith_def] at hrep
  obtain ⟨hInt, hMem, -⟩ := hrep
  rintro c hc rfl rfl ⟨hk₁, hk₂⟩
  have hIc := (TimeDiscretisation.isInterval_iff T c.src c.dst (hf c).1 (hf c).2).mp (hInt c hc)
  obtain ⟨t₁, ht₁, hlo₁, -⟩ := hMem c hc k₁ hk₁
  obtain ⟨t₂, ht₂, -, hhi₂⟩ := hMem c hc k₂ hk₂
  rw [mem_dispatchInterval_iff] at ht₁ ht₂
  rcases hIc.2.2.2 t ht_mem with hle | hge <;> omega

/-- Theorem (Significant time points, Shu et al. Theorem 1, `sections/variants.tex:84-87`):
if $\mathcal{T}_{uv}$ contains a time point in
$(\overline{t}_{k_1}(v) - \tau(uv), \underline{t}_{k_2}(u)]$, then $k_1$ and $k_2$ cannot be
consolidated on arc $uv$ in any $\mathcal{T}$-representable solution. -/
theorem significant_time_points (I : SNDInstance V K)
    {u w : V} (_huv : I.network.Adj u w)
    {k₁ k₂ : K} (_hne : k₁ ≠ k₂)
    (_hk₁ : k₁ ∈ I.feasibleCommodities u w) (_hk₂ : k₂ ∈ I.feasibleCommodities u w)
    (_hconf : I.ldt k₁ w < (I.edt k₂ u + I.travelTime u w : ℤ))
    {T : TimeDiscretisation I}
    (ht : ∃ t ∈ T.points u w,
      I.ldt k₁ w - (I.travelTime u w : ℤ) < (t : ℤ) ∧ t ≤ I.edt k₂ u)
    (S : SNDSolution I) (hrep : S.IsRepresentable T) :
    ∀ c ∈ S.consolidations, c.src = u → c.dst = w →
      ¬ (k₁ ∈ c.commodities ∧ k₂ ∈ c.commodities) :=
  I.not_consolidated_of_mem_significantInterval ht S hrep

/-- A single-arc walk $(u, k_2)(v, k_1)$ is $\mathcal{T}$-relaxed too-long whenever
$\mathcal{T}_{uv}$ contains a point in $(\overline{t}_{k_1}(v) - \tau(uv), \underline{t}_{k_2}(u)]$
(`sections/variants.tex:88`). -/
theorem singleArc_isRelaxedTooLong_of_mem_significantInterval (I : SNDInstance V K)
    {T : TimeDiscretisation I} {D : Digraph (V × K)} {u w : V} {k₁ k₂ : K}
    (e : D.AdjHom (u, k₂) (w, k₁))
    (ht : ∃ t ∈ T.points u w, t ∈ I.significantInterval u w k₁ k₂) :
    I.IsRelaxedTooLong T ((ArrowWalk.nil (Q := D.AdjHom) (u, k₂)).cons e) := by
  obtain ⟨t, ht_mem, ht_int⟩ := ht
  rw [mem_significantInterval_iff] at ht_int
  rw [isRelaxedTooLong_iff, relaxedArrivalTime_cons, relaxedArrivalTime_nil]
  have hrd := T.le_roundDown ht_mem ht_int.2
  dsimp only
  omega

end SNDInstance

/-- Repositionable interval $I(t) = \bigcap_{J \in \mathcal{F} : \text{assign}(J) = t} J$ for a
hitting-set assignment (`sections/variants.tex:96`). -/
def repositionInterval (F : Set (Set ℕ)) (assign : Set ℕ → ℕ) (t : ℕ) : Set ℕ :=
  {t' : ℕ | ∀ J ∈ F, assign J = t → t' ∈ J}

@[simp]
lemma mem_repositionInterval_iff (F : Set (Set ℕ)) (assign : Set ℕ → ℕ) (t t' : ℕ) :
    t' ∈ repositionInterval F assign t ↔ ∀ J ∈ F, assign J = t → t' ∈ J := by rfl

/-- Every assigned hitting-set point lies in its own repositionable interval. -/
lemma mem_repositionInterval_self {F : Set (Set ℕ)} {assign : Set ℕ → ℕ}
    (hassign : ∀ J ∈ F, assign J ∈ J) (t : ℕ) :
    t ∈ repositionInterval F assign t := by
  intro J hJ heq
  rw [← heq]
  exact hassign J hJ

/-- Hitting-set repositioning invariance (`sections/variants.tex:95-98`): replacing each
hitting-set point $t \in T_{\mathrm{arc}}$ by any $t' \in I(t)$ still hits every interval in
$\mathcal{I}_{uv}$. -/
theorem hittingSet_reposition_hits_significantIntervals (I : SNDInstance V K) (u w : V)
    (T_arc T'_arc : Finset ℕ) (assign : Set ℕ → ℕ)
    (hassign : ∀ J ∈ I.significantIntervals u w, assign J ∈ T_arc ∧ assign J ∈ J)
    (hrep : ∀ t ∈ T_arc,
      ∃ t' ∈ T'_arc, t' ∈ repositionInterval (I.significantIntervals u w) assign t) :
    ∀ J ∈ I.significantIntervals u w, ∃ t' ∈ T'_arc, t' ∈ J := by
  intro J hJ
  obtain ⟨ht_mem, -⟩ := hassign J hJ
  obtain ⟨t', ht'_mem, ht'_in⟩ := hrep (assign J) ht_mem
  exact ⟨t', ht'_mem, ht'_in J hJ rfl⟩

/-- Corollary of hitting-set repositioning (`sections/variants.tex:95-98`): any time
discretisation containing at least one repositioned point from each $I(t)$ prevents all
conflicting consolidations of feasible commodities on arc $(u, v)$. -/
theorem not_consolidated_of_repositioned_hittingSet (I : SNDInstance V K) (u w : V)
    (T_arc T'_arc : Finset ℕ) (assign : Set ℕ → ℕ)
    (hassign : ∀ J ∈ I.significantIntervals u w, assign J ∈ T_arc ∧ assign J ∈ J)
    (hrep : ∀ t ∈ T_arc,
      ∃ t' ∈ T'_arc, t' ∈ repositionInterval (I.significantIntervals u w) assign t)
    (T : TimeDiscretisation I) (hsub : ∀ t' ∈ T'_arc, t' ∈ T.points u w)
    (S : SNDSolution I) (hS : S.IsRepresentable T) :
    ∀ k₁ ∈ I.feasibleCommodities u w, ∀ k₂ ∈ I.feasibleCommodities u w,
      I.ldt k₁ w < (I.edt k₂ u + I.travelTime u w : ℤ) →
      ∀ c ∈ S.consolidations, c.src = u → c.dst = w →
        ¬ (k₁ ∈ c.commodities ∧ k₂ ∈ c.commodities) := by
  intro k₁ hk₁ k₂ hk₂ hconf
  have hJ : I.significantInterval u w k₁ k₂ ∈ I.significantIntervals u w :=
    (I.mem_significantIntervals_iff u w _).mpr ⟨k₁, hk₁, k₂, hk₂, hconf, rfl⟩
  obtain ⟨t', ht'_mem, ht'_in⟩ :=
    hittingSet_reposition_hits_significantIntervals I u w T_arc T'_arc assign hassign hrep _ hJ
  exact I.not_consolidated_of_mem_significantInterval ⟨t', hsub t' ht'_mem, ht'_in⟩ S hS

end SignificantTimePoints

end Papers.arxiv_2609_39269
