module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagata Acharya, "A Gauge Sign Rule for
   Quantum Rotor Networks", arXiv:2609.18969 (v1), https://arxiv.org/abs/2609.18969. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Compact $U(1)$ Graph Connections and Wilson Loop Fluxes

Formalizes Section 2.1 ("Rotor networks and the loop flux") and the discrete Poincaré lemma
from Section 2.2 of Swagata Acharya, *A Gauge Sign Rule for Quantum Rotor Networks*
(`arXiv:2609.18969v1`).

## Main declarations

* `Papers.arxiv_2609_18969.U1Connection`: skew-symmetric compact $U(1)$ link-phase assignment
  $\theta_{ij} = -\theta_{ji}$ on a simple graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$.
* `Papers.arxiv_2609_18969.U1Connection.gaugeTransform`: site gauge transformation
  $\theta_{ij} \mapsto \theta_{ij} + \chi_i - \chi_j$.
* `Papers.arxiv_2609_18969.U1Connection.walkPhase` and `loopFlux`: real walk holonomy and
  modulo-$2\pi$ Wilson loop flux $W_{\mathcal{C}} = \sum_{(ij)\in\mathcal{C}} \theta_{ij}
  \pmod{2\pi}$.
* `Papers.arxiv_2609_18969.U1Connection.loopFlux_gaugeTransform`: gauge invariance of Wilson
  loop fluxes around closed walks.
* `Papers.arxiv_2609_18969.U1Connection.IsFluxFree`: vanishing of all cycle fluxes modulo $2\pi$.
* `Papers.arxiv_2609_18969.U1Connection.isFluxFree_iff_exists_potential`: discrete Poincaré
  lemma characterizing flux-free $U(1)$ connections as discrete gradients modulo $2\pi$.
* `Papers.arxiv_2609_18969.U1Connection.isFluxFree_of_isAcyclic`: every $U(1)$ connection on
  a forest or tree is flux-free.

## Source correspondence

* `paper.tex` (`\label{eq:loopflux}` / Section 2.1, lines 76–102;
  discrete Poincaré lemma in Section 2.2, lines 146–155).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18969

open SimpleGraph

universe u

/-- A compact $U(1)$ connection on a simple graph `G`, specified by real link phases
`phase u v` satisfying skew-symmetry `phase u v = -phase v u`. -/
@[ext]
structure U1Connection {V : Type u} (G : SimpleGraph V) where
  /-- Link phase $\theta_{uv}$ assigned to directed pairs of vertices. -/
  phase : V → V → ℝ
  /-- Antisymmetry of link phases under orientation reversal: $\theta_{uv} = -\theta_{vu}$. -/
  skew : ∀ u v : V, phase u v = -phase v u

namespace U1Connection

variable {V : Type u} {G : SimpleGraph V}

/-- The trivial zero-flux $U(1)$ connection with $\theta_{uv} = 0$ on every link. -/
def zero (G : SimpleGraph V) : U1Connection G where
  phase _ _ := 0
  skew _ _ := by ring

instance : Zero (U1Connection G) := ⟨zero G⟩

@[simp]
theorem zero_phase (u v : V) : (0 : U1Connection G).phase u v = 0 :=
  rfl

@[simp]
theorem phase_self (θ : U1Connection G) (u : V) : θ.phase u u = 0 := by
  have h := θ.skew u u
  linarith

theorem phase_swap (θ : U1Connection G) (u v : V) : θ.phase v u = -θ.phase u v :=
  θ.skew v u

/-- Site gauge transformation shifting each link phase by a vertex potential gradient:
$\theta_{uv} \mapsto \theta_{uv} + \chi_u - \chi_v$. -/
def gaugeTransform (θ : U1Connection G) (χ : V → ℝ) : U1Connection G where
  phase u v := θ.phase u v + χ u - χ v
  skew u v := by
    rw [θ.skew u v]
    ring

@[simp]
theorem gaugeTransform_phase (θ : U1Connection G) (χ : V → ℝ) (u v : V) :
    (θ.gaugeTransform χ).phase u v = θ.phase u v + χ u - χ v :=
  rfl

@[simp]
theorem gaugeTransform_zero (θ : U1Connection G) : θ.gaugeTransform 0 = θ := by
  ext u v
  simp

theorem gaugeTransform_add (θ : U1Connection G) (χ₁ χ₂ : V → ℝ) :
    (θ.gaugeTransform χ₁).gaugeTransform χ₂ = θ.gaugeTransform (χ₁ + χ₂) := by
  ext u v
  simp
  ring

theorem gaugeTransform_sub (θ : U1Connection G) (χ : V → ℝ) :
    (θ.gaugeTransform χ).gaugeTransform (-χ) = θ := by
  rw [gaugeTransform_add, add_neg_cancel, gaugeTransform_zero]

/-- Real holonomy (accumulated link phase) of a $U(1)$ connection along a graph walk. -/
def walkPhase (θ : U1Connection G) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ w _ _ p => θ.phase u w + walkPhase θ p

@[simp]
theorem walkPhase_nil (θ : U1Connection G) (u : V) :
    θ.walkPhase (.nil : G.Walk u u) = 0 :=
  rfl

@[simp]
theorem walkPhase_cons (θ : U1Connection G) {u w v : V} (h : G.Adj u w) (p : G.Walk w v) :
    θ.walkPhase (.cons h p) = θ.phase u w + θ.walkPhase p :=
  rfl

@[simp]
theorem walkPhase_append (θ : U1Connection G) {u w v : V}
    (p : G.Walk u w) (q : G.Walk w v) :
    θ.walkPhase (p.append q) = θ.walkPhase p + θ.walkPhase q := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp [ih, add_assoc]

@[simp]
theorem walkPhase_copy (θ : U1Connection G) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    θ.walkPhase (p.copy hu hv) = θ.walkPhase p := by
  subst hu hv
  rfl

@[simp]
theorem walkPhase_reverse (θ : U1Connection G) {u v : V} (p : G.Walk u v) :
    θ.walkPhase p.reverse = -θ.walkPhase p := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, walkPhase_append, ih, walkPhase_cons, walkPhase_nil,
      θ.skew b a, walkPhase_cons]
    ring

/-- Under a site gauge transformation $\theta_{uv} \mapsto \theta_{uv} + \chi_u - \chi_v$,
the holonomy along any walk from $u$ to $v$ shifts only by the boundary difference
$\chi_u - \chi_v$. -/
theorem walkPhase_gaugeTransform (θ : U1Connection G) (χ : V → ℝ) {u v : V} (p : G.Walk u v) :
    (θ.gaugeTransform χ).walkPhase p = θ.walkPhase p + χ u - χ v := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [walkPhase_cons, gaugeTransform_phase, ih, walkPhase_cons]
    ring

/-- The Wilson loop flux $W_{\mathcal{C}} = \sum_{(ij)\in\mathcal{C}} \theta_{ij} \pmod{2\pi}$
of a closed walk `c` valued in `Real.Angle` ($\mathbb{R}/2\pi\mathbb{Z}$). -/
noncomputable def loopFlux (θ : U1Connection G) {v : V} (c : G.Walk v v) : Real.Angle :=
  (θ.walkPhase c : Real.Angle)

theorem loopFlux_def (θ : U1Connection G) {v : V} (c : G.Walk v v) :
    θ.loopFlux c = (θ.walkPhase c : Real.Angle) :=
  rfl

@[simp]
theorem loopFlux_nil (θ : U1Connection G) (v : V) :
    θ.loopFlux (.nil : G.Walk v v) = 0 := by
  simp [loopFlux]

@[simp]
theorem walkPhase_zero {u v : V} (p : G.Walk u v) :
    (0 : U1Connection G).walkPhase p = 0 := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

@[simp]
theorem loopFlux_zero (v : V) (c : G.Walk v v) :
    (0 : U1Connection G).loopFlux c = 0 := by
  simp [loopFlux]

/-- Exact gauge invariance of Wilson loop fluxes: for every closed walk `c` and site gauge
potential `χ`, the loop flux $W_{\mathcal{C}}$ is unchanged. -/
@[simp]
theorem loopFlux_gaugeTransform (θ : U1Connection G) (χ : V → ℝ) {v : V} (c : G.Walk v v) :
    (θ.gaugeTransform χ).loopFlux c = θ.loopFlux c := by
  simp [loopFlux, walkPhase_gaugeTransform]

/-- A $U(1)$ connection is *flux-free* if every simple cycle of `G` has vanishing Wilson loop
flux modulo $2\pi$. -/
def IsFluxFree (θ : U1Connection G) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → θ.loopFlux c = 0

theorem isFluxFree_zero (G : SimpleGraph V) : (0 : U1Connection G).IsFluxFree :=
  fun _ c _ ↦ loopFlux_zero _ c

@[simp]
theorem isFluxFree_gaugeTransform_iff (θ : U1Connection G) (χ : V → ℝ) :
    (θ.gaugeTransform χ).IsFluxFree ↔ θ.IsFluxFree := by
  simp [IsFluxFree]

private noncomputable def walkAngle (θ : U1Connection G) {u v : V} (p : G.Walk u v) : Real.Angle :=
  (θ.walkPhase p : Real.Angle)

private theorem walkAngle_cons (θ : U1Connection G) {u w v : V} (h : G.Adj u w) (p : G.Walk w v) :
    walkAngle θ (.cons h p) = (θ.phase u w : Real.Angle) + walkAngle θ p := by
  simp [walkAngle]

private theorem walkAngle_append (θ : U1Connection G) {u w v : V}
    (p : G.Walk u w) (q : G.Walk w v) :
    walkAngle θ (p.append q) = walkAngle θ p + walkAngle θ q := by
  simp [walkAngle]

private theorem walkAngle_reverse (θ : U1Connection G) {u v : V} (p : G.Walk u v) :
    walkAngle θ p.reverse = -walkAngle θ p := by
  simp [walkAngle]

private theorem exists_isPath_walkAngle_eq (θ : U1Connection G) (hθ : θ.IsFluxFree)
    {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ w.length ∧ walkAngle θ w = walkAngle θ p := by
  classical
  induction w with
  | nil => exact ⟨.nil, Walk.IsPath.nil, le_rfl, rfl⟩
  | @cons a b c h w ih =>
    obtain ⟨p, hp, hp_len, hp_eq⟩ := ih
    by_cases ha : a ∈ p.support
    · have hflux0 : walkAngle θ (.cons h (p.takeUntil a ha)) = 0 := by
        by_cases he : s(a, b) ∈ (p.takeUntil a ha).edges
        · have heq := (hp.takeUntil ha).eq_adj_toWalk_of_mem_edges (Sym2.eq_swap ▸ he)
          rw [heq]
          simp [walkAngle, Adj.toWalk, θ.skew a b]
        · have hcyc : (Walk.cons h (p.takeUntil a ha)).IsCycle :=
            (Walk.cons_isCycle_iff (p := p.takeUntil a ha) h).mpr ⟨hp.takeUntil ha, he⟩
          exact hθ _ hcyc
      refine ⟨p.dropUntil a ha, hp.dropUntil ha, ?_, ?_⟩
      · have hdrop_le : (p.dropUntil a ha).length ≤ p.length := Walk.length_dropUntil_le_length p ha
        simp only [Walk.length_cons]
        omega
      · have hspec := p.take_spec ha
        calc
          walkAngle θ (.cons h w)
              = (θ.phase a b : Real.Angle) + walkAngle θ p := by
                rw [walkAngle_cons, hp_eq]
          _ = (θ.phase a b : Real.Angle) +
                walkAngle θ ((p.takeUntil a ha).append (p.dropUntil a ha)) := by
                rw [hspec]
          _ = walkAngle θ (.cons h (p.takeUntil a ha)) + walkAngle θ (p.dropUntil a ha) := by
                rw [walkAngle_append, walkAngle_cons, add_assoc]
          _ = walkAngle θ (p.dropUntil a ha) := by
                rw [hflux0, zero_add]
    · refine ⟨.cons h p, hp.cons ha, ?_, ?_⟩
      · simp only [Walk.length_cons]
        omega
      · rw [walkAngle_cons, walkAngle_cons, hp_eq]

private theorem walkAngle_eq_of_isPath (θ : U1Connection G) (hθ : θ.IsFluxFree)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath) :
    walkAngle θ p = walkAngle θ q := by
  classical
  induction hn : p.length using Nat.strongRec generalizing u v p q with
  | ind n ih =>
    by_cases hpq : p = q
    · exact congrArg (walkAngle θ) hpq
    · by_cases hw : ∃ w, w ∈ p.support ∧ w ∈ q.support ∧ w ≠ u ∧ w ≠ v
      · obtain ⟨w, hwp, hwq, hwu, hwv⟩ := hw
        have h1 := ih (p.takeUntil w hwp).length
          (hn ▸ Walk.length_takeUntil_lt_length hwp hwv)
          (p.takeUntil w hwp) (q.takeUntil w hwq) (hp.takeUntil hwp) (hq.takeUntil hwq) rfl
        have h2 := ih (p.dropUntil w hwp).length
          (hn ▸ Walk.length_dropUntil_lt_length hwp hwu)
          (p.dropUntil w hwp) (q.dropUntil w hwq) (hp.dropUntil hwp) (hq.dropUntil hwq) rfl
        calc
          walkAngle θ p
              = walkAngle θ ((p.takeUntil w hwp).append (p.dropUntil w hwp)) := by
                rw [p.take_spec hwp]
          _ = walkAngle θ (p.takeUntil w hwp) + walkAngle θ (p.dropUntil w hwp) :=
                walkAngle_append θ _ _
          _ = walkAngle θ (q.takeUntil w hwq) + walkAngle θ (q.dropUntil w hwq) := by
                rw [h1, h2]
          _ = walkAngle θ ((q.takeUntil w hwq).append (q.dropUntil w hwq)) :=
                (walkAngle_append θ _ _).symm
          _ = walkAngle θ q := by rw [q.take_spec hwq]
      · have hdisj : p.support.tail.Disjoint q.reverse.support.tail := by
          rw [List.disjoint_left]
          intro w hwp hwq
          have hwp' : w ∈ p.support := List.mem_of_mem_tail hwp
          have hwu : w ≠ u := by
            intro hwu_eq
            have hnodup := hp.support_nodup
            cases p with
            | nil => simp at hwp
            | cons _ _ =>
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hwp hnodup
              exact hnodup.1 (hwu_eq ▸ hwp)
          have hwq_rev : w ∈ q.reverse.support := List.mem_of_mem_tail hwq
          have hwq' : w ∈ q.support := by
            simpa [Walk.support_reverse] using hwq_rev
          have hwv : w ≠ v := by
            intro hwv_eq
            have hnodup := hq.reverse.support_nodup
            cases hqr : q.reverse with
            | nil => simp [hqr] at hwq
            | cons _ _ =>
              simp only [hqr, Walk.support_cons, List.tail_cons, List.nodup_cons] at hwq hnodup
              exact hnodup.1 (hwv_eq ▸ hwq)
          exact hw ⟨w, hwp', hwq', hwu, hwv⟩
        have hlen : 1 < p.length ∨ 1 < q.reverse.length := by
          by_contra hle
          push Not at hle
          rw [Walk.length_reverse] at hle
          cases p with
          | nil =>
            cases q with
            | nil => exact hpq rfl
            | cons hq1 q' => simp at hq
          | @cons _ b _ hp1 p' =>
            cases p' with
            | nil =>
              cases q with
              | nil => simp at hp
              | @cons _ c _ hq1 q' =>
                cases q' with
                | nil => exact hpq rfl
                | cons _ _ => simp at hle
            | cons _ _ => simp at hle
        have hcyc : (p.append q.reverse).IsCycle :=
          hp.isCycle_append hq.reverse hdisj hlen
        have hflux0 : walkAngle θ (p.append q.reverse) = 0 := hθ _ hcyc
        rw [walkAngle_append, walkAngle_reverse, add_neg_eq_zero] at hflux0
        exact hflux0

/-- If `θ` is flux-free on all cycles, then any two walks with the same endpoints have equal
holonomy modulo $2\pi$. -/
theorem walkAngle_eq_of_isFluxFree (θ : U1Connection G) (hθ : θ.IsFluxFree)
    {u v : V} (w₁ w₂ : G.Walk u v) :
    (θ.walkPhase w₁ : Real.Angle) = (θ.walkPhase w₂ : Real.Angle) := by
  obtain ⟨p₁, hp₁, _, h₁⟩ := exists_isPath_walkAngle_eq θ hθ w₁
  obtain ⟨p₂, hp₂, _, h₂⟩ := exists_isPath_walkAngle_eq θ hθ w₂
  exact h₁.trans ((walkAngle_eq_of_isPath θ hθ p₁ p₂ hp₁ hp₂).trans h₂.symm)

/-- A $U(1)$ connection is flux-free on all simple cycles if and only if every closed walk has
vanishing loop flux modulo $2\pi$. -/
theorem isFluxFree_iff_forall_closed_walk (θ : U1Connection G) :
    θ.IsFluxFree ↔ ∀ ⦃v : V⦄ (c : G.Walk v v), θ.loopFlux c = 0 := by
  refine ⟨fun hθ v c ↦ ?_, fun hall v c _ ↦ hall c⟩
  simpa [loopFlux] using walkAngle_eq_of_isFluxFree θ hθ c .nil

/-- **Discrete Poincaré Lemma on Graphs** (Section 2.2): a compact $U(1)$ connection has
vanishing loop flux on every cycle if and only if there exists a site potential
$\alpha : V \to \mathbb{R}$ such that $\theta_{uv} \equiv \alpha_u - \alpha_v \pmod{2\pi}$ on
every edge of `G`. -/
theorem isFluxFree_iff_exists_potential (θ : U1Connection G) :
    θ.IsFluxFree ↔
      ∃ α : V → ℝ, ∀ ⦃u v : V⦄, G.Adj u v →
        (θ.phase u v : Real.Angle) = (α u - α v : Real.Angle) := by
  classical
  constructor
  · intro hθ
    let root : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
    have hroot_rep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (root c) = c :=
      fun c ↦ c.exists_rep.choose_spec
    have hreach : ∀ v : V, G.Reachable v (root (G.connectedComponentMk v)) := by
      intro v
      exact ConnectedComponent.exact (hroot_rep (G.connectedComponentMk v)).symm
    let walkToRoot : ∀ v : V, G.Walk v (root (G.connectedComponentMk v)) :=
      fun v ↦ (hreach v).some
    let α : V → ℝ := fun v ↦ θ.walkPhase (walkToRoot v)
    refine ⟨α, fun u v hadj ↦ ?_⟩
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound hadj.reachable
    let w₁ : G.Walk u (root (G.connectedComponentMk u)) := walkToRoot u
    let w₂ : G.Walk u (root (G.connectedComponentMk u)) :=
      Walk.cons hadj ((walkToRoot v).copy rfl (congrArg root hcomp.symm))
    have hangle := walkAngle_eq_of_isFluxFree θ hθ w₁ w₂
    have hw₂ : (θ.walkPhase w₂ : Real.Angle) =
        (θ.phase u v : Real.Angle) + (α v : Real.Angle) := by
      simp [w₂, α]
    have hαu : (θ.walkPhase w₁ : Real.Angle) = (α u : Real.Angle) := rfl
    rw [hαu, hw₂] at hangle
    calc
      (θ.phase u v : Real.Angle)
          = ((θ.phase u v : Real.Angle) + (α v : Real.Angle)) - (α v : Real.Angle) := by
            abel
      _ = (α u : Real.Angle) - (α v : Real.Angle) := by rw [← hangle]
      _ = (α u - α v : Real.Angle) := (Real.Angle.coe_sub _ _).symm
  · rintro ⟨α, hα⟩ v c _
    have hwalk : ∀ {a b : V} (p : G.Walk a b),
        (θ.walkPhase p : Real.Angle) = (α a - α b : Real.Angle) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z h p ih =>
        simp only [walkPhase_cons, Real.Angle.coe_add, hα h, ih]
        abel
    simp [loopFlux, hwalk c]

/-- Completeness of Wilson loop fluxes: two $U(1)$ connections on `G` have identical loop fluxes
modulo $2\pi$ on all cycles if and only if they are gauge-equivalent modulo $2\pi$. -/
theorem forall_loopFlux_eq_iff_gauge_equiv (θ₁ θ₂ : U1Connection G) :
    (∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → θ₁.loopFlux c = θ₂.loopFlux c) ↔
      ∃ χ : V → ℝ, ∀ ⦃u v : V⦄, G.Adj u v →
        (θ₂.phase u v : Real.Angle) = ((θ₁.gaugeTransform χ).phase u v : Real.Angle) := by
  let diff : U1Connection G :=
    { phase := fun u v ↦ θ₂.phase u v - θ₁.phase u v
      skew := fun u v ↦ by rw [θ₂.skew u v, θ₁.skew u v]; ring }
  have hdiff_walk : ∀ {a b : V} (p : G.Walk a b),
      diff.walkPhase p = θ₂.walkPhase p - θ₁.walkPhase p := by
    intro a b p
    induction p with
    | nil => simp [diff]
    | cons h p ih => simp [diff, ih]; ring
  have hdiff_free : diff.IsFluxFree ↔
      ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → θ₁.loopFlux c = θ₂.loopFlux c := by
    simp only [IsFluxFree, loopFlux, hdiff_walk, Real.Angle.coe_sub, sub_eq_zero]
    exact ⟨fun h v c hc ↦ (h c hc).symm, fun h v c hc ↦ (h c hc).symm⟩
  rw [← hdiff_free, isFluxFree_iff_exists_potential]
  refine ⟨?_, ?_⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun u v hadj ↦ ?_⟩
    have h1 := hχ hadj
    simp only [diff, Real.Angle.coe_sub, sub_eq_iff_eq_add] at h1
    simp only [gaugeTransform_phase, Real.Angle.coe_add, Real.Angle.coe_sub]
    rw [h1]
    abel
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun u v hadj ↦ ?_⟩
    have h1 := hχ hadj
    simp only [gaugeTransform_phase, Real.Angle.coe_add, Real.Angle.coe_sub] at h1
    simp only [diff, Real.Angle.coe_sub]
    rw [h1]
    abel

/-- On any acyclic graph (forest or tree), every $U(1)$ connection is flux-free. -/
theorem isFluxFree_of_isAcyclic (hG : G.IsAcyclic) (θ : U1Connection G) : θ.IsFluxFree :=
  fun _ c hc ↦ False.elim (hG c hc)

end U1Connection

end Papers.arxiv_2609_18969
