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

public import Papers.arxiv_2609_39269.RelaxationNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer Program Formulation for R-SND

This module formalizes the integer program (`a:mip`) for R-SND on the time-expanded network
$D_{\mathcal{T}}$ from `sections/relaxation-mip.tex:1-60`, the simple-path outdegree remark, and
the exact bidirectional equivalence between R-SND solutions and simple-path IP solutions, all
under standard Lean axioms.

## Main declarations

- `TENArc`, `TENArc.tail`, `TENArc.head`, `TENArc.AvailableFor`:
  full arc set $A(D_{\mathcal{T}}) = A_{\mathrm{T}} \cup A_{\mathrm{H}}$, timed endpoints, and
  commodity subnetwork availability.
- `RSNDIPFeasible`, `RSNDIPSimplePath`, `rsndIPObj`:
  feasibility, simple-path outdegree constraint, and objective value of the R-SND integer program.
- `RSNDIPFeasible.simplePath_iff_available_outdegree`,
  `RSNDIPFeasible.exists_simple_path_of_simplePath`:
  formalization of the simple-path outdegree remark (`sections/relaxation-mip.tex:42-51`).
- `SNDSolution.IsRepresentableWith.exists_rsndIPFeasible_of_merged`,
  `SNDSolution.IsRepresentableWith.exists_rsndIPFeasible`,
  `RSNDIPFeasible.exists_representable_solution`:
  bidirectional equivalence between $\mathcal{T}$-representable R-SND solutions and simple-path
  solutions of the R-SND integer program.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### Full Arc Set and Availability in $D_{\mathcal{T}}$ -/

/-- Full arc set $A(D_{\mathcal{T}}) = A_{\mathrm{T}} \cup A_{\mathrm{H}}$
(`sections/relaxation-mip.tex:16`). -/
abbrev TENArc (I : SNDInstance V K) (T : TimeDiscretisation I) :=
  TransportArc I T ⊕ HoldingArc I T

/-- Tail timed node of an arc in $D_{\mathcal{T}}$. -/
noncomputable def TENArc.tail {I : SNDInstance V K} {T : TimeDiscretisation I} :
    TENArc I T → V × ℕ
  | Sum.inl b => (b.src, tailTime I T b)
  | Sum.inr e => (e.node, e.t₁)

@[simp]
lemma TENArc.tail_inl {I : SNDInstance V K} {T : TimeDiscretisation I} (b : TransportArc I T) :
    TENArc.tail (Sum.inl b : TENArc I T) = (b.src, tailTime I T b) := by rfl

@[simp]
lemma TENArc.tail_inr {I : SNDInstance V K} {T : TimeDiscretisation I} (e : HoldingArc I T) :
    TENArc.tail (Sum.inr e : TENArc I T) = (e.node, e.t₁) := by rfl

/-- Head timed node of an arc in $D_{\mathcal{T}}$. -/
def TENArc.head {I : SNDInstance V K} {T : TimeDiscretisation I} : TENArc I T → V × ℕ
  | Sum.inl b => (b.dst, headTime b)
  | Sum.inr e => (e.node, e.t₂)

@[simp]
lemma TENArc.head_inl {I : SNDInstance V K} {T : TimeDiscretisation I} (b : TransportArc I T) :
    TENArc.head (Sum.inl b : TENArc I T) = (b.dst, headTime b) := by rfl

@[simp]
lemma TENArc.head_inr {I : SNDInstance V K} {T : TimeDiscretisation I} (e : HoldingArc I T) :
    TENArc.head (Sum.inr e : TENArc I T) = (e.node, e.t₂) := by rfl

/-- Commodity availability in $D_{\mathcal{T}, k}$ (`sections/relaxation-mip.tex:17`): holding arcs
are always available; transport arcs require $I \cap I_k(a) \neq \emptyset$. -/
def TENArc.AvailableFor {I : SNDInstance V K} {T : TimeDiscretisation I}
    (e : TENArc I T) (k : K) : Prop :=
  match e with
  | Sum.inl b => b.AvailableFor k
  | Sum.inr _ => True

@[simp]
lemma TENArc.availableFor_inl {I : SNDInstance V K} {T : TimeDiscretisation I}
    (b : TransportArc I T) (k : K) :
    TENArc.AvailableFor (Sum.inl b : TENArc I T) k ↔ b.AvailableFor k := by rfl

@[simp]
lemma TENArc.availableFor_inr {I : SNDInstance V K} {T : TimeDiscretisation I}
    (e : HoldingArc I T) (k : K) :
    TENArc.AvailableFor (Sum.inr e : TENArc I T) k ↔ True := by rfl

/-! ### Integer Program (`a:mip`) for R-SND -/

/-- Feasibility of `(x, y)` for the R-SND integer program (`sections/relaxation-mip.tex:23-38`). -/
def RSNDIPFeasible [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ) : Prop :=
  (∀ k e, x k e = 0 ∨ x k e = 1) ∧
  (∀ k e, ¬ TENArc.AvailableFor e k → x k e = 0) ∧
  (∀ k v, ∀ t ∈ nodeTimes I T v,
    (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.tail e = (v, t)), (x k e : ℤ)) -
    (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.head e = (v, t)), (x k e : ℤ)) =
      if (v, t) = oHat I k then 1 else if (v, t) = dHat I T k then -1 else 0) ∧
  (∀ b : TransportArc I T,
    ∑ k : K, I.demand k * x k (Sum.inl b) ≤ I.vehCap b.src b.dst * y b)

lemma rsndIPFeasible_def [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ) :
    RSNDIPFeasible I T x y =
      ((∀ k e, x k e = 0 ∨ x k e = 1) ∧
        (∀ k e, ¬ TENArc.AvailableFor e k → x k e = 0) ∧
        (∀ k v, ∀ t ∈ nodeTimes I T v,
          (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.tail e = (v, t)),
              (x k e : ℤ)) -
          (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.head e = (v, t)),
              (x k e : ℤ)) =
            if (v, t) = oHat I k then 1 else if (v, t) = dHat I T k then -1 else 0) ∧
        (∀ b : TransportArc I T,
          ∑ k : K, I.demand k * x k (Sum.inl b) ≤ I.vehCap b.src b.dst * y b)) := by rfl

/-- Simple-path node-outdegree constraint from the remark (`sections/relaxation-mip.tex:47`). -/
def RSNDIPSimplePath [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) : Prop :=
  ∀ k v, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), x k (Sum.inl b) ≤ 1

lemma rsndIPSimplePath_def [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) :
    RSNDIPSimplePath I T x =
      (∀ k v, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
        x k (Sum.inl b) ≤ 1) := by rfl

/-- Objective value of the R-SND integer program (`sections/relaxation-mip.tex:25`). -/
noncomputable def rsndIPObj (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ) : ℕ :=
  (∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * x k (Sum.inl b)) +
    ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b

lemma rsndIPObj_def (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ) :
    rsndIPObj I T x y =
      (∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * x k (Sum.inl b)) +
        ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b := by rfl

/-! ### Simple-Path Outdegree Remark (`sections/relaxation-mip.tex:42-51`) -/

/-- Under R-SND IP feasibility, bounding the outdegree over available arcs in $D_{\mathcal{T}, k}$
at every physical node is equivalent to `RSNDIPSimplePath`. -/
theorem RSNDIPFeasible.simplePath_iff_available_outdegree [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {x : K → TENArc I T → ℕ} {y : TransportArc I T → ℕ}
    (hfeas : RSNDIPFeasible I T x y) :
    RSNDIPSimplePath I T x ↔
      ∀ k v (s : Finset (TransportArc I T)),
        (∀ b ∈ s, b.src = v ∧ b.AvailableFor k) → ∑ b ∈ s, x k (Sum.inl b) ≤ 1 := by
  classical
  rw [rsndIPSimplePath_def]
  constructor
  · intro hsp k v s hs
    have hsub : s ⊆ Finset.univ.filter (fun b : TransportArc I T => b.src = v) := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hs b hb).1⟩
    exact (Finset.sum_le_sum_of_subset hsub).trans (hsp k v)
  · intro hav k v
    let s := (Finset.univ.filter (fun b : TransportArc I T => b.src = v)).filter
      (fun b => b.AvailableFor k)
    have hsub : s ⊆ Finset.univ.filter (fun b : TransportArc I T => b.src = v) :=
      Finset.filter_subset _ _
    have heq : ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
        x k (Sum.inl b) = ∑ b ∈ s, x k (Sum.inl b) := by
      symm
      refine Finset.sum_subset hsub fun b hb hnot => ?_
      have hna : ¬ b.AvailableFor k := fun ha =>
        hnot (Finset.mem_filter.mpr ⟨hb, ha⟩)
      exact hfeas.2.1 k (Sum.inl b) hna
    rw [heq]
    exact hav k v s fun b hb => by
      rcases Finset.mem_filter.mp hb with ⟨hbv, ha⟩
      exact ⟨(Finset.mem_filter.mp hbv).2, ha⟩

/-- Remark (`sections/relaxation-mip.tex:42-51`): adding the node-outdegree constraint
`RSNDIPSimplePath` guarantees that every commodity follows a simple physical $o_k$-$d_k$ path of
selected available transport arcs satisfying consecutive linking. -/
theorem RSNDIPFeasible.exists_simple_path_of_simplePath [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {x : K → TENArc I T → ℕ} {y : TransportArc I T → ℕ}
    (hfeas : RSNDIPFeasible I T x y) (hsp : RSNDIPSimplePath I T x) (k : K) :
    ∃ (p : ArrowWalk I.network.AdjHom (I.origin k) (I.dest k))
      (arcOf : V → V → TransportArc I T),
      p.IsPath ∧
      (∀ u v, (u, v) ∈ walkArcPairs p →
        (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧
        (arcOf u v).AvailableFor k ∧ x k (Sum.inl (arcOf u v)) = 1) ∧
      (∀ u v w, (u, v) ∈ walkArcPairs p → (v, w) ∈ walkArcPairs p →
        (arcOf u v).l + I.travelTime u v ≤ (arcOf v w).r - 1) := by
  classical
  obtain ⟨p, arcOf, hp, harc, hlink⟩ :=
    ten_flow_to_path (I := I) (T := T) (nodeTimes I T) (tailTime I T) headTime
      (I.origin_ne_dest k) (zero_mem_nodeTimes I T (I.origin k))
      (Finset.max'_mem _ (nodeTimes_nonempty I T (I.dest k)))
      (x k) (hfeas.1 k)
      (fun b _ => tailTime_mem_nodeTimes I T b) (fun b _ => headTime_mem_nodeTimes I T b)
      (fun v t ht => by
        have hfc := hfeas.2.2.1 k v t ht
        rw [sum_filter_sum_type, sum_filter_sum_type] at hfc
        simpa [TENArc.tail, TENArc.head, oHat_apply, dHat_def, Prod.mk.injEq] using hfc)
      (hsp k)
  refine ⟨p, arcOf, hp, fun u v huv => ?_, fun u v w huv hvw => ?_⟩
  · obtain ⟨hs, hd, hx1⟩ := harc u v huv
    have hav : (arcOf u v).AvailableFor k := by
      by_contra hnot
      have h0 := hfeas.2.1 k (Sum.inl (arcOf u v)) hnot
      omega
    exact ⟨hs, hd, hav, hx1⟩
  · obtain ⟨hs₁, hd₁, _⟩ := harc u v huv
    obtain ⟨hs₂, _, _⟩ := harc v w hvw
    have hdst : (arcOf u v).dst = (arcOf v w).src := hd₁.trans hs₂.symm
    have hle := (headTime_le_tailTime_iff I T hdst).mp (hlink u v w huv hvw)
    simpa [hs₁, hd₁] using hle

/-! ### Bidirectional Equivalence Between R-SND and the R-SND IP -/

/-- R-SND → IP (merged case, exact objective equality): a $\mathcal{T}$-representable solution whose
consolidations on each arc have distinct intervals maps to a feasible simple-path IP solution with
equal objective value. -/
theorem SNDSolution.IsRepresentableWith.exists_rsndIPFeasible_of_merged [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {S : SNDSolution I} {h : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsRepresentableWith T h)
    (hdist : ∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations,
      c₁.src = c₂.src → c₁.dst = c₂.dst → h c₁ = h c₂ → c₁ = c₂) :
    ∃ (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ),
      RSNDIPFeasible I T x y ∧ RSNDIPSimplePath I T x ∧ rsndIPObj I T x y = S.cost := by
  classical
  rw [SNDSolution.isRepresentableWith_def] at hrep
  have hdef : Nonempty (TransportArc I T) := by
    let k₀ : K := Classical.arbitrary K
    obtain ⟨z, hpair⟩ := S.exists_arc_from_origin k₀
    have hc₀ := S.consolidationOf_spec k₀ (I.origin k₀) z hpair
    exact ⟨⟨_, _, _, _, S.cons_adj _ hc₀.1, hrep.1 _ hc₀.1⟩⟩
  let b₀ : TransportArc I T := Classical.choice hdef
  let arcOf : K → V → V → TransportArc I T := fun k u v =>
    if huv : (u, v) ∈ walkArcPairs (S.path k) then
      let c := S.consolidationOf k u v huv
      ⟨c.src, c.dst, (h c).1, (h c).2,
        S.cons_adj c (S.consolidationOf_spec k u v huv).1,
        hrep.1 c (S.consolidationOf_spec k u v huv).1⟩
    else b₀
  have harcOf : ∀ k u v (huv : (u, v) ∈ walkArcPairs (S.path k)),
      let c := S.consolidationOf k u v huv
      arcOf k u v = ⟨c.src, c.dst, (h c).1, (h c).2,
        S.cons_adj c (S.consolidationOf_spec k u v huv).1,
        hrep.1 c (S.consolidationOf_spec k u v huv).1⟩ := fun k u v huv => by
    simp [arcOf, huv]
  have hflow_k : ∀ k : K, ∃ xk : TENArc I T → ℕ,
      (∀ e, xk e = 0 ∨ xk e = 1) ∧
      (∀ b : TransportArc I T,
        xk (Sum.inl b) = if (b.src, b.dst) ∈ walkArcPairs (S.path k) ∧ arcOf k b.src b.dst = b
          then 1 else 0) ∧
      (∀ v : V, ∀ t ∈ nodeTimes I T v,
        (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.tail e = (v, t)), (xk e : ℤ)) -
        (∑ e ∈ Finset.univ.filter (fun e : TENArc I T => TENArc.head e = (v, t)), (xk e : ℤ)) =
          if (v, t) = oHat I k then 1 else if (v, t) = dHat I T k then -1 else 0) ∧
      (∀ v : V, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
        xk (Sum.inl b) ≤ 1) := by
    intro k
    obtain ⟨xk, hbin, hxT, _, hfc, hsp⟩ := path_to_ten_flow (I := I) (T := T)
      (nodeTimes I T) (tailTime I T) headTime (I.origin_ne_dest k)
      (zero_mem_nodeTimes I T (I.origin k))
      (Finset.max'_mem _ (nodeTimes_nonempty I T (I.dest k)))
      (S.path k) (S.path_isPath k) (arcOf k)
      (fun u v huv => by rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.1)
      (fun u v huv => by rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.2.1)
      (fun u v huv => by
        have hs : (arcOf k u v).src = u := by
          rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.1
        have hm := tailTime_mem_nodeTimes I T (arcOf k u v)
        rwa [hs] at hm)
      (fun u v huv => by
        have hd : (arcOf k u v).dst = v := by
          rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.2.1
        have hm := headTime_mem_nodeTimes I T (arcOf k u v)
        rwa [hd] at hm)
      (fun _ _ => Nat.zero_le _)
      (fun u hu => Finset.le_max' _ _ (by
        have hd : (arcOf k u (I.dest k)).dst = I.dest k := by
          rw [harcOf k u (I.dest k) hu]
          exact (S.consolidationOf_spec k u (I.dest k) hu).2.2.1
        have hm := headTime_mem_nodeTimes I T (arcOf k u (I.dest k))
        rwa [hd] at hm))
      (fun u v w huv hvw => by
        have h1 := harcOf k u v huv
        have h2 := harcOf k v w hvw
        have hsp1 := S.consolidationOf_spec k u v huv
        have hsp2 := S.consolidationOf_spec k v w hvw
        have hdst : (arcOf k u v).dst = (arcOf k v w).src := by
          rw [h1, h2]; exact hsp1.2.2.1.trans hsp2.2.1.symm
        rw [headTime_le_tailTime_iff I T hdst, h1, h2]
        exact hrep.2.2 _ hsp1.1 _ hsp2.1 k hsp1.2.2.2 hsp2.2.2.2
          (hsp1.2.2.1.trans hsp2.2.1.symm))
    refine ⟨xk, hbin, hxT, fun v t ht => ?_, hsp⟩
    have hfc' := hfc v t ht
    rw [sum_filter_sum_type, sum_filter_sum_type]
    simpa [TENArc.tail, TENArc.head, oHat_apply, dHat_def, Prod.mk.injEq] using hfc'
  let x : K → TENArc I T → ℕ := fun k => (hflow_k k).choose
  have hx_spec : ∀ k, _ := fun k => (hflow_k k).choose_spec
  obtain ⟨hcap, hobj⟩ := merged_solution_obj_eq S h hrep.1 hdist arcOf harcOf
    (fun k b => x k (Sum.inl b)) (fun k b => (hx_spec k).2.1 b)
  refine ⟨x, fun b => SNDSolution.ceilDiv (∑ k : K, I.demand k * x k (Sum.inl b))
    (I.vehCap b.src b.dst), ⟨fun k => (hx_spec k).1, ?_, fun k => (hx_spec k).2.2.1, hcap⟩,
    fun k => (hx_spec k).2.2.2, hobj⟩
  intro k e hnot
  rcases e with b | e
  · dsimp only [x]
    rw [(hx_spec k).2.1 b]; split_ifs with hc
    · exfalso; apply hnot
      have hsp := S.consolidationOf_spec k b.src b.dst hc.1
      have h1 := harcOf k b.src b.dst hc.1
      have h1' := h1.symm.trans hc.2
      have hsrc : (S.consolidationOf k b.src b.dst hc.1).src = b.src :=
        congrArg TransportArc.src h1'
      have hdst : (S.consolidationOf k b.src b.dst hc.1).dst = b.dst :=
        congrArg TransportArc.dst h1'
      have hl : (h (S.consolidationOf k b.src b.dst hc.1)).1 = b.l :=
        congrArg TransportArc.l h1'
      have hr : (h (S.consolidationOf k b.src b.dst hc.1)).2 = b.r :=
        congrArg TransportArc.r h1'
      have hrep_k := hrep.2.1 _ hsp.1 k hsp.2.2.2
      rw [hsrc, hdst, hl, hr] at hrep_k
      exact (TENArc.availableFor_inl b k).mpr ((TransportArc.availableFor_iff b k).mpr hrep_k)
    · rfl
  · exact absurd trivial hnot

/-- R-SND → IP (`sections/relaxation-mip.tex:53-60`): every $\mathcal{T}$-representable solution
yields a feasible simple-path IP solution with objective at most `S.cost`. -/
theorem SNDSolution.IsRepresentableWith.exists_rsndIPFeasible [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {S : SNDSolution I} {h : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsRepresentableWith T h) :
    ∃ (x : K → TENArc I T → ℕ) (y : TransportArc I T → ℕ),
      RSNDIPFeasible I T x y ∧ RSNDIPSimplePath I T x ∧ rsndIPObj I T x y ≤ S.cost := by
  obtain ⟨S', h', _, hrep', hcost, hdist⟩ := S.mergeSameInterval T h hrep
  obtain ⟨x, y, hfeas, hsp, hobj⟩ := hrep'.exists_rsndIPFeasible_of_merged hdist
  exact ⟨x, y, hfeas, hsp, hobj.le.trans hcost⟩

/-- IP → R-SND (`sections/relaxation-mip.tex:53-60`): every feasible IP solution satisfying the
simple-path constraint yields a $\mathcal{T}$-representable solution with cost at most the IP
objective. -/
theorem RSNDIPFeasible.exists_representable_solution [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {x : K → TENArc I T → ℕ} {y : TransportArc I T → ℕ}
    (hfeas : RSNDIPFeasible I T x y) (hsp : RSNDIPSimplePath I T x) :
    ∃ S : SNDSolution I, S.IsRepresentable T ∧ S.cost ≤ rsndIPObj I T x y := by
  classical
  have hex_k : ∀ k : K, ∃ (p : ArrowWalk I.network.AdjHom (I.origin k) (I.dest k))
      (arcOf : V → V → TransportArc I T),
      p.IsPath ∧
      (∀ u v, (u, v) ∈ walkArcPairs p →
        (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧ x k (Sum.inl (arcOf u v)) = 1) ∧
      (∀ u v w, (u, v) ∈ walkArcPairs p → (v, w) ∈ walkArcPairs p →
        headTime (arcOf u v) ≤ tailTime I T (arcOf v w)) := fun k =>
    ten_flow_to_path (I := I) (T := T) (nodeTimes I T) (tailTime I T) headTime
      (I.origin_ne_dest k) (zero_mem_nodeTimes I T (I.origin k))
      (Finset.max'_mem _ (nodeTimes_nonempty I T (I.dest k)))
      (x k) (hfeas.1 k)
      (fun b _ => tailTime_mem_nodeTimes I T b) (fun b _ => headTime_mem_nodeTimes I T b)
      (fun v t ht => by
        have hfc := hfeas.2.2.1 k v t ht
        rw [sum_filter_sum_type, sum_filter_sum_type] at hfc
        simpa [TENArc.tail, TENArc.head, oHat_apply, dHat_def, Prod.mk.injEq] using hfc)
      (hsp k)
  let P : ∀ k : K, ArrowWalk I.network.AdjHom (I.origin k) (I.dest k) :=
    fun k => (hex_k k).choose
  let arcOf : K → V → V → TransportArc I T := fun k => (hex_k k).choose_spec.choose
  have hP : ∀ k, (P k).IsPath := fun k => (hex_k k).choose_spec.choose_spec.1
  have harc : ∀ k u v, (u, v) ∈ walkArcPairs (P k) →
      (arcOf k u v).src = u ∧ (arcOf k u v).dst = v ∧ x k (Sum.inl (arcOf k u v)) = 1 :=
    fun k => (hex_k k).choose_spec.choose_spec.2.1
  have hlink : ∀ k u v w, (u, v) ∈ walkArcPairs (P k) → (v, w) ∈ walkArcPairs (P k) →
      headTime (arcOf k u v) ≤ tailTime I T (arcOf k v w) :=
    fun k => (hex_k k).choose_spec.choose_spec.2.2
  obtain ⟨S, h, _, hcons, hcost⟩ := xy_to_solution (fun k b => x k (Sum.inl b)) y
    hfeas.2.2.2 P hP arcOf harc
  refine ⟨S, ?_, hcost⟩
  rw [SNDSolution.isRepresentable_iff]
  refine ⟨h, ?_⟩
  rw [SNDSolution.isRepresentableWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hs, hd, hh, _⟩ := hcons c hc
    rw [hs, hd, hh]; exact b.isInterval
  · intro c hc k hk
    obtain ⟨b, hs, hd, hh, hck⟩ := hcons c hc
    obtain ⟨hpair, heq⟩ := hck k hk
    have hx1 : x k (Sum.inl b) = 1 := heq ▸ (harc k b.src b.dst hpair).2.2
    have hav : b.AvailableFor k := by
      by_contra hnot; have := hfeas.2.1 k (Sum.inl b) hnot; omega
    simpa [hs, hd, hh] using hav
  · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    obtain ⟨b₁, hs₁, hd₁, hh₁, hck₁⟩ := hcons c₁ hc₁
    obtain ⟨b₂, hs₂, hd₂, hh₂, hck₂⟩ := hcons c₂ hc₂
    obtain ⟨hp₁, heq₁⟩ := hck₁ k hk₁
    obtain ⟨hp₂, heq₂⟩ := hck₂ k hk₂
    have hb_dst : b₁.dst = b₂.src := hd₁.symm.trans (hdst.trans hs₂)
    have hle := hlink k b₁.src b₁.dst b₂.dst hp₁ (hb_dst ▸ hp₂)
    rw [heq₁, hb_dst, heq₂] at hle
    have hle' := (headTime_le_tailTime_iff I T hb_dst).mp hle
    simpa [hs₁, hd₁, hh₁, hh₂] using hle'

end Papers.arxiv_2609_39269
