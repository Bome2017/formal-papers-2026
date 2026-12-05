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

public import Papers.arxiv_2609_18969.Applications
public import Papers.arxiv_2609_18969.Hamiltonian

/-!
# Benchmark Lattice Geometries and Concrete Frustrated Rotor Realizations

Formalizes the three benchmark lattice geometries analyzed in Sections 3.1–3.3 and Section 6
of Swagata Acharya, *A Gauge Sign Rule for Quantum Rotor Networks* (`arXiv:2609.18969v1`):

1. **Single ring $C_\ell$** (`ringGraph ℓ`, perimeter $\ell \ge 3$): exact flux-free criterion
   in terms of the single loop flux $W$, and gauge-equivalence between concentrating flux $W$
   on a single bond versus distributing $W/\ell$ uniformly around all $\ell$ bonds.
2. **Triangular strip of $L$ triangles** (`triangularStripGraph L` on $L + 2$ sites): exact
   flux-free criterion in terms of the $L$ elementary triangle fluxes.
3. **Square ladder of $L$ plaquettes** (`squareLadderGraph L` on $N = 2(L + 1)$ sites, local
   Hilbert-space dimension $d = 2 n_{\max} + 1$): exact flux-free criterion in terms of the $L$
   elementary plaquette fluxes and top-leg flux threading.
4. **Joint non-vacuity witnesses**: explicit frustrated ($W = \pi$) and unfrustrated ($W = 0$)
   triangular rotor networks and slave-rotor Hubbard models (`ringGraph 3`), verifying non-empty
   joint satisfaction of all network, matrix, thermodynamic, and slave-rotor hypotheses.

## Main declarations

* `Papers.arxiv_2609_18969.ringGraph`, `ringWalk`, `ringGraph_isFluxFree_iff`, and
  `ringSingleEdgeConnection_loopFlux_eq_uniform`: single-loop geometry and gauge-invariant flux
  placement.
* `Papers.arxiv_2609_18969.triangularStripGraph`, `triangleWalk`, and
  `triangularStripGraph_isFluxFree_iff`: $L$-triangle strip geometry.
* `Papers.arxiv_2609_18969.squareLadderGraph`, `squareLadderGraph_site_count`,
  `plaquetteWalk`, `squareLadderGraph_isFluxFree_iff`, and `topLegFluxConnection`:
  $L$-plaquette square ladder geometry.
* `Papers.arxiv_2609_18969.triangleRotorNetwork`, `frustratedTriangle_not_isSignFree`,
  `unfrustratedTriangle_observables`, `chiralTriangleSlaveRotor`, and
  `uniformTriangleSlaveRotor`: concrete non-vacuity and sign-problem witnesses.

## Source correspondence

* `paper.tex` (Section 3.1 lines 187–188, Section 3.2 lines
  214–243, Section 4.1 lines 382–390, and Section 6 lines 501–524).
-/

@[expose] public section

namespace Papers.arxiv_2609_18969

open SimpleGraph

/-! ### 1. Single-Ring Geometry $C_\ell$ -/

/-- The single-ring simple graph $C_\ell$ on `Fin ℓ` (for $\ell \ge 3$), connecting vertex $i$ to
$(i + 1) \bmod \ell$ (Section 3.2, line 215; Section 6, line 510). -/
def ringGraph (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : SimpleGraph (Fin ℓ) where
  Adj i j := (i.val + 1) % ℓ = j.val ∨ (j.val + 1) % ℓ = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    have hi := i.isLt
    rcases h with h1 | h1
    · by_cases hlt : i.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · have heq : i.val + 1 = ℓ := by omega
        rw [heq, Nat.mod_self] at h1
        have hi0 : i.val = 0 := h1.symm
        omega
    · by_cases hlt : i.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · have heq : i.val + 1 = ℓ := by omega
        rw [heq, Nat.mod_self] at h1
        have hi0 : i.val = 0 := h1.symm
        omega⟩

theorem ringGraph_adj_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (k : ℕ) (hk : k + 1 < ℓ) :
    (ringGraph ℓ hℓ).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  exact Or.inl (Nat.mod_eq_of_lt hk)

theorem ringGraph_adj_last_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (ringGraph ℓ hℓ).Adj ⟨ℓ - 1, by omega⟩ ⟨0, by omega⟩ := by
  refine Or.inl ?_
  have h1 : ℓ - 1 + 1 = ℓ := by omega
  simp [h1]

/-- Forward path along `ringGraph ℓ hℓ` from vertex `0` to vertex `k` (`k < ℓ`). -/
def ringPrefixWalk (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : ∀ (k : ℕ) (hk : k < ℓ),
    (ringGraph ℓ hℓ).Walk ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
    (ringPrefixWalk ℓ hℓ k (by omega)).append (.cons (ringGraph_adj_succ hℓ k hk) .nil)

theorem ringPrefixWalk_length (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (k : ℕ) (hk : k < ℓ) :
    (ringPrefixWalk ℓ hℓ k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [ringPrefixWalk, ih]

theorem ringPrefixWalk_support_val (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (k : ℕ) (hk : k < ℓ) :
    (ringPrefixWalk ℓ hℓ k hk).support.map Fin.val = List.range (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ringPrefixWalk, Walk.support_append, ih (by omega), Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.map_append, List.map_cons, List.map_nil,
      List.range_succ]

/-- Elementary closed cycle of perimeter $\ell$ around `ringGraph ℓ hℓ`. -/
def ringWalk (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (ringGraph ℓ hℓ).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  (ringPrefixWalk ℓ hℓ (ℓ - 1) (by omega)).append (.cons (ringGraph_adj_last_zero hℓ) .nil)

theorem ringWalk_length (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (ringWalk ℓ hℓ).length = ℓ := by
  simp only [ringWalk, Walk.length_append, ringPrefixWalk_length, Walk.length_cons,
    Walk.length_nil]
  omega

theorem ringWalk_isCycle (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (ringWalk ℓ hℓ).IsCycle := by
  let pre := ringPrefixWalk ℓ hℓ (ℓ - 1) (by omega)
  have hpre_val : pre.support.map Fin.val = List.range ℓ := by
    have hsub : ℓ - 1 + 1 = ℓ := by omega
    simpa [pre, hsub] using ringPrefixWalk_support_val ℓ hℓ (ℓ - 1) (by omega)
  have hpre_nodup : pre.support.Nodup :=
    List.Nodup.of_map Fin.val (hpre_val ▸ List.nodup_range)
  have hpath : pre.IsPath := (Walk.isPath_def _).mpr hpre_nodup
  have hpre_head : pre.support = ⟨0, by omega⟩ :: pre.support.tail := by
    cases h : pre.support with
    | nil =>
      rw [h] at hpre_val
      cases ℓ with
      | zero => omega
      | succ m => simp [List.range_succ] at hpre_val
    | cons v vs =>
      have hv0 : v = ⟨0, by omega⟩ := by
        apply Fin.ext
        have hhead := congrArg List.head? hpre_val
        rw [h] at hhead
        cases ℓ with
        | zero => omega
        | succ m =>
          rw [List.range_succ_eq_map] at hhead
          simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhead
          exact hhead
      subst hv0
      rfl
  have hnot_mem : s((⟨ℓ - 1, by omega⟩ : Fin ℓ), (⟨0, by omega⟩ : Fin ℓ)) ∉ pre.edges := by
    have hedge_mem : ∀ (m : ℕ) (hm : m < ℓ),
        s((⟨ℓ - 1, by omega⟩ : Fin ℓ), (⟨0, by omega⟩ : Fin ℓ)) ∉
          (ringPrefixWalk ℓ hℓ m hm).edges := by
      intro m hm
      induction m with
      | zero => simp [ringPrefixWalk]
      | succ m ihm =>
        simp only [ringPrefixWalk, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
          List.mem_append, List.mem_singleton]
        rintro (hold | hnew)
        · exact ihm (by omega) hold
        · rw [Sym2.eq_iff] at hnew
          rcases hnew with ⟨_, hb⟩ | ⟨ha, hb2⟩
          · have hb' : 0 = m + 1 := Fin.mk.inj hb
            omega
          · have ha' : ℓ - 1 = m + 1 := Fin.mk.inj ha
            have hb2' : 0 = m := Fin.mk.inj hb2
            omega
    exact hedge_mem (ℓ - 1) (by omega)
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ringWalk, Walk.isTrail_def, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, true_and, List.mem_singleton]
    refine ⟨hpath.edges_nodup, ?_⟩
    intro e he1 e2 he2
    subst he2
    exact fun h ↦ hnot_mem (h ▸ he1)
  · intro hnil
    have hlen := congrArg Walk.length hnil
    rw [ringWalk_length ℓ hℓ, Walk.length_nil] at hlen
    omega
  · have hsupp :
        (ringWalk ℓ hℓ).support = ⟨0, by omega⟩ :: (pre.support.tail ++ [⟨0, by omega⟩]) := by
      simp only [ringWalk, Walk.support_append, Walk.support_cons, Walk.support_nil]
      rw [hpre_head]
      rfl
    rw [hsupp, List.tail_cons, List.nodup_append]
    have hcons_nodup : (⟨0, by omega⟩ :: pre.support.tail).Nodup := hpre_head ▸ hpre_nodup
    rw [List.nodup_cons] at hcons_nodup
    refine ⟨hcons_nodup.2, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact fun hxy ↦ hcons_nodup.1 (hxy ▸ hx)

/-- A compact $U(1)$ connection on the single ring $C_\ell$ is flux-free if and only if its
single Wilson loop flux $W = \theta_{0,1} + \dots + \theta_{\ell-1,0} \pmod{2\pi}$ vanishes. -/
theorem ringGraph_isFluxFree_iff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (θ : U1Connection (ringGraph ℓ hℓ)) :
    θ.IsFluxFree ↔ θ.loopFlux (ringWalk ℓ hℓ) = 0 := by
  refine ⟨fun h ↦ h _ (ringWalk_isCycle ℓ hℓ), fun hflux ↦ ?_⟩
  rw [U1Connection.isFluxFree_iff_exists_potential]
  let α : Fin ℓ → ℝ := fun i ↦ -θ.walkPhase (ringPrefixWalk ℓ hℓ i.val i.isLt)
  refine ⟨α, ?_⟩
  have hstep : ∀ (k : ℕ) (hk : k + 1 < ℓ),
      (θ.phase ⟨k, by omega⟩ ⟨k + 1, hk⟩ : Real.Angle) =
        (α ⟨k, by omega⟩ - α ⟨k + 1, hk⟩ : Real.Angle) := by
    intro k hk
    have hwalk : θ.walkPhase (ringPrefixWalk ℓ hℓ (k + 1) hk) =
        θ.walkPhase (ringPrefixWalk ℓ hℓ k (by omega)) +
          θ.phase ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp [ringPrefixWalk]
    dsimp [α]
    rw [hwalk]
    congr 1
    ring
  have hlast :
      (θ.phase ⟨ℓ - 1, by omega⟩ ⟨0, by omega⟩ : Real.Angle) =
        (α ⟨ℓ - 1, by omega⟩ - α ⟨0, by omega⟩ : Real.Angle) := by
    have h0 : θ.walkPhase (ringPrefixWalk ℓ hℓ 0 (by omega)) = 0 := rfl
    have hloop :
        (θ.walkPhase (ringPrefixWalk ℓ hℓ (ℓ - 1) (by omega)) +
          θ.phase ⟨ℓ - 1, by omega⟩ ⟨0, by omega⟩ : Real.Angle) = 0 := by
      simpa [ringWalk, U1Connection.loopFlux_def] using hflux
    dsimp [α]
    rw [h0, Real.Angle.coe_zero, neg_zero, sub_zero, add_eq_zero_iff_neg_eq] at *
    exact hloop.symm
  intro u v hadj
  have hdir : ∀ a b : Fin ℓ, (a.val + 1) % ℓ = b.val →
      (θ.phase a b : Real.Angle) = (α a - α b : Real.Angle) := by
    intro a b hab
    have ha_lt := a.isLt
    by_cases hlt : a.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt] at hab
      have hb : b = ⟨a.val + 1, hlt⟩ := Fin.ext hab.symm
      rw [hb]
      exact hstep a.val hlt
    · have ha1 : a.val + 1 = ℓ := by omega
      rw [ha1, Nat.mod_self] at hab
      have ha : a = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb : b = ⟨0, by omega⟩ := Fin.ext hab.symm
      rw [ha, hb]
      exact hlast
  change (u.val + 1) % ℓ = v.val ∨ (v.val + 1) % ℓ = u.val at hadj
  rcases hadj with h1 | h2
  · exact hdir u v h1
  · have hrev := hdir v u h2
    rw [θ.skew u v, Real.Angle.coe_neg, hrev]
    abel

/-- Connection on `ringGraph ℓ hℓ` concentrating all flux $W$ on the single bond $(0, 1)$
(Section 3.1, lines 187–188). -/
def ringSingleEdgeConnection (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (W : ℝ) : U1Connection (ringGraph ℓ hℓ) where
  phase u v :=
    if u = ⟨0, by omega⟩ ∧ v = ⟨1, by omega⟩ then W
    else if u = ⟨1, by omega⟩ ∧ v = ⟨0, by omega⟩ then -W
    else 0
  skew u v := by
    split_ifs with h1 h2 h3 h4 <;> simp_all

@[simp]
theorem ringSingleEdgeConnection_phase (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (W : ℝ) (u v : Fin ℓ) :
    (ringSingleEdgeConnection ℓ hℓ W).phase u v =
      if u = ⟨0, by omega⟩ ∧ v = ⟨1, by omega⟩ then W
      else if u = ⟨1, by omega⟩ ∧ v = ⟨0, by omega⟩ then -W
      else 0 :=
  rfl

/-- Connection on `ringGraph ℓ hℓ` spreading flux $W$ uniformly as $W / \ell$ across all $\ell$
oriented bonds (Section 3.1, lines 187–188). -/
noncomputable def ringUniformConnection (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (W : ℝ) :
    U1Connection (ringGraph ℓ hℓ) where
  phase u v :=
    if (u.val + 1) % ℓ = v.val then W / (ℓ : ℝ)
    else if (v.val + 1) % ℓ = u.val then -(W / (ℓ : ℝ))
    else 0
  skew u v := by
    have hu := u.isLt
    have hv := v.isLt
    split_ifs with h1 h2
    · exfalso
      by_cases h1lt : u.val + 1 < ℓ <;> by_cases h2lt : v.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt h1lt] at h1
        rw [Nat.mod_eq_of_lt h2lt] at h2
        omega
      · rw [Nat.mod_eq_of_lt h1lt] at h1
        have hv1 : v.val + 1 = ℓ := by omega
        rw [hv1, Nat.mod_self] at h2
        have hu0 : u.val = 0 := h2.symm
        rw [hu0] at h1 h1lt
        omega
      · have hu1 : u.val + 1 = ℓ := by omega
        rw [hu1, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt h2lt] at h2
        have hv0 : v.val = 0 := h1.symm
        rw [hv0] at h2 h2lt
        omega
      · have hu1 : u.val + 1 = ℓ := by omega
        rw [hu1, Nat.mod_self] at h1
        have hv0 : v.val = 0 := h1.symm
        rw [hv0] at h2lt
        omega
    · ring
    · ring
    · simp

@[simp]
theorem ringUniformConnection_phase (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (W : ℝ) (u v : Fin ℓ) :
    (ringUniformConnection ℓ hℓ W).phase u v =
      if (u.val + 1) % ℓ = v.val then W / (ℓ : ℝ)
      else if (v.val + 1) % ℓ = u.val then -(W / (ℓ : ℝ))
      else 0 :=
  rfl

/-- Placing flux $W$ on a single edge of $C_\ell$ and spreading $W/\ell$ uniformly over all $\ell$
edges yield the exact same Wilson loop flux $W \pmod{2\pi}$ (and hence identical spectrum,
partition function, and average sign $\langle s \rangle$, Section 3.1 lines 187–188). -/
theorem ringSingleEdgeConnection_loopFlux_eq_uniform {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (W : ℝ) :
    (ringSingleEdgeConnection ℓ hℓ W).loopFlux (ringWalk ℓ hℓ) =
      (ringUniformConnection ℓ hℓ W).loopFlux (ringWalk ℓ hℓ) := by
  have hpre_single : ∀ (k : ℕ) (hk : k < ℓ),
      (ringSingleEdgeConnection ℓ hℓ W).walkPhase (ringPrefixWalk ℓ hℓ k hk) =
        if k = 0 then 0 else W := by
    intro k hk
    induction k with
    | zero => simp [ringPrefixWalk]
    | succ k ih =>
      simp only [ringPrefixWalk, U1Connection.walkPhase_append, U1Connection.walkPhase_cons,
        U1Connection.walkPhase_nil, add_zero, ih (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        simp [ringSingleEdgeConnection_phase]
      · have hne : (⟨k, by omega⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := by
          intro h
          exact hk0 (Fin.mk.inj h)
        simp [ringSingleEdgeConnection_phase, hk0, hne]
  have hpre_unif : ∀ (k : ℕ) (hk : k < ℓ),
      (ringUniformConnection ℓ hℓ W).walkPhase (ringPrefixWalk ℓ hℓ k hk) =
        (k : ℝ) * (W / (ℓ : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp [ringPrefixWalk]
    | succ k ih =>
      simp only [ringPrefixWalk, U1Connection.walkPhase_append, U1Connection.walkPhase_cons,
        U1Connection.walkPhase_nil, add_zero, ih (by omega), ringUniformConnection_phase,
        Nat.mod_eq_of_lt hk, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
  have hsingle_walk : (ringSingleEdgeConnection ℓ hℓ W).walkPhase (ringWalk ℓ hℓ) = W := by
    have hl1 : ℓ - 1 ≠ 0 := by omega
    have hne : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := by
      intro h
      exact hl1 (Fin.mk.inj h)
    rw [ringWalk, U1Connection.walkPhase_append, hpre_single (ℓ - 1) (by omega),
      U1Connection.walkPhase_cons, U1Connection.walkPhase_nil]
    simp only [hl1, ↓reduceIte, ringSingleEdgeConnection_phase, hne, false_and, Fin.mk.injEq]
    split_ifs with h1
    · omega
    · ring
  have hunif_walk : (ringUniformConnection ℓ hℓ W).walkPhase (ringWalk ℓ hℓ) = W := by
    have h1 : ℓ - 1 + 1 = ℓ := by omega
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ringWalk, U1Connection.walkPhase_append, hpre_unif (ℓ - 1) (by omega),
      U1Connection.walkPhase_cons, U1Connection.walkPhase_nil, add_zero,
      ringUniformConnection_phase, h1, Nat.mod_self, ↓reduceIte]
    have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
      exact_mod_cast h1
    calc
      ((ℓ - 1 : ℕ) : ℝ) * (W / (ℓ : ℝ)) + W / (ℓ : ℝ)
          = (((ℓ - 1 : ℕ) : ℝ) + 1) * (W / (ℓ : ℝ)) := by ring
      _ = (ℓ : ℝ) * (W / (ℓ : ℝ)) := by rw [hcast]
      _ = W := mul_div_cancel₀ W hℓ_ne
  simp [U1Connection.loopFlux_def, hsingle_walk, hunif_walk]

/-! ### 2. Triangular Strip of $L$ Triangles -/

/-- The triangular strip of $L$ triangles on $L + 2$ sites (`Fin (L + 2)`), with spine edges
$\{i, i+1\}$ ($0 \le i \le L$) and diagonal edges $\{i, i+2\}$ ($0 \le i < L$)
(Section 3.2, line 228; Section 6, line 510). -/
def triangularStripGraph (L : ℕ) : SimpleGraph (Fin (L + 2)) where
  Adj i j :=
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (i.val + 2 = j.val ∨ j.val + 2 = i.val)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by omega⟩

theorem triangularStripGraph_adj_succ (L k : ℕ) (hk : k + 1 < L + 2) :
    (triangularStripGraph L).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
  Or.inl (Or.inl rfl)

theorem triangularStripGraph_adj_diag (L k : ℕ) (hk : k + 2 < L + 2) :
    (triangularStripGraph L).Adj ⟨k, by omega⟩ ⟨k + 2, hk⟩ :=
  Or.inr (Or.inl rfl)

/-- Elementary closed walk around the $t$-th triangle $(t, t+1, t+2)$ of
`triangularStripGraph L`. -/
def triangleWalk (L : ℕ) (t : Fin L) :
    (triangularStripGraph L).Walk ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ :=
  .cons (triangularStripGraph_adj_succ L t.val (by omega))
    (.cons (triangularStripGraph_adj_succ L (t.val + 1) (by omega))
      (.cons (triangularStripGraph_adj_diag L t.val (by omega)).symm .nil))

theorem triangleWalk_length (L : ℕ) (t : Fin L) :
    (triangleWalk L t).length = 3 :=
  rfl

theorem triangleWalk_isCycle (L : ℕ) (t : Fin L) :
    (triangleWalk L t).IsCycle := by
  rw [Walk.isCycle_def]
  simp only [triangleWalk, Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil,
    Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, ne_eq, reduceCtorEq, not_false_eq_true,
    Sym2.eq_iff, Fin.mk.injEq, and_true, true_and]
  omega

private def stripPotentialAux (L : ℕ) (θ : U1Connection (triangularStripGraph L)) :
    ∀ k : ℕ, k < L + 2 → ℝ
  | 0, _ => 0
  | k + 1, hk => stripPotentialAux L θ k (by omega) - θ.phase ⟨k, by omega⟩ ⟨k + 1, hk⟩

/-- A $U(1)$ connection on the $L$-triangle strip is flux-free if and only if each of the $L$
elementary triangle fluxes vanishes modulo $2\pi$. -/
theorem triangularStripGraph_isFluxFree_iff (L : ℕ) (θ : U1Connection (triangularStripGraph L)) :
    θ.IsFluxFree ↔ ∀ t : Fin L, θ.loopFlux (triangleWalk L t) = 0 := by
  refine ⟨fun h t ↦ h _ (triangleWalk_isCycle L t), fun htri ↦ ?_⟩
  rw [U1Connection.isFluxFree_iff_exists_potential]
  let α : Fin (L + 2) → ℝ := fun i ↦ stripPotentialAux L θ i.val i.isLt
  have hspine : ∀ (k : ℕ) (hk : k + 1 < L + 2),
      (θ.phase ⟨k, by omega⟩ ⟨k + 1, hk⟩ : Real.Angle) =
        (α ⟨k, by omega⟩ - α ⟨k + 1, hk⟩ : Real.Angle) := by
    intro k hk
    dsimp [α, stripPotentialAux]
    congr 1
    ring
  have hdiag : ∀ (k : ℕ) (hk : k + 2 < L + 2),
      (θ.phase ⟨k, by omega⟩ ⟨k + 2, hk⟩ : Real.Angle) =
        (α ⟨k, by omega⟩ - α ⟨k + 2, hk⟩ : Real.Angle) := by
    intro k hk
    have ht := htri ⟨k, by omega⟩
    simp only [triangleWalk, U1Connection.loopFlux_def, U1Connection.walkPhase_cons,
      U1Connection.walkPhase_nil, add_zero, θ.skew ⟨k + 2, hk⟩ ⟨k, by omega⟩,
      Real.Angle.coe_add, Real.Angle.coe_neg] at ht
    rw [hspine k (by omega), hspine (k + 1) hk] at ht
    have hk2 : (⟨k + 1 + 1, hk⟩ : Fin (L + 2)) = ⟨k + 2, hk⟩ := rfl
    rw [hk2] at ht
    calc
      (θ.phase ⟨k, by omega⟩ ⟨k + 2, hk⟩ : Real.Angle)
          = ((α ⟨k, by omega⟩ - α ⟨k + 1, by omega⟩) +
              ((α ⟨k + 1, by omega⟩ - α ⟨k + 2, hk⟩) +
              -(θ.phase ⟨k, by omega⟩ ⟨k + 2, hk⟩ : Real.Angle))) +
              (θ.phase ⟨k, by omega⟩ ⟨k + 2, hk⟩ : Real.Angle) := by
            rw [ht, zero_add]
      _ = α ⟨k, by omega⟩ - α ⟨k + 2, hk⟩ := by abel
  refine ⟨α, fun u v hadj ↦ ?_⟩
  change (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
    (u.val + 2 = v.val ∨ v.val + 2 = u.val) at hadj
  rcases hadj with (h1 | h1) | (h2 | h2)
  · have hv : v = ⟨u.val + 1, by omega⟩ := Fin.ext h1.symm
    rw [hv]
    exact hspine u.val (by omega)
  · have hu : u = ⟨v.val + 1, by omega⟩ := Fin.ext h1.symm
    rw [hu, θ.skew, Real.Angle.coe_neg, hspine v.val (by omega)]
    abel
  · have hv : v = ⟨u.val + 2, by omega⟩ := Fin.ext h2.symm
    rw [hv]
    exact hdiag u.val (by omega)
  · have hu : u = ⟨v.val + 2, by omega⟩ := Fin.ext h2.symm
    rw [hu, θ.skew, Real.Angle.coe_neg, hdiag v.val (by omega)]
    abel

/-! ### 3. Square Ladder of $L$ Plaquettes -/

/-- The square ladder of $L$ plaquettes on $N = 2(L + 1)$ sites (`Fin (L + 1) × Fin 2`), with
vertical rung edges $((x, 0), (x, 1))$ and horizontal bottom/top leg edges $((x, y), (x + 1, y))$
(Section 3.2, line 229; Section 6, line 511). -/
def squareLadderGraph (L : ℕ) : SimpleGraph (Fin (L + 1) × Fin 2) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 rfl
    · omega⟩

theorem squareLadderGraph_site_count (L : ℕ) :
    Fintype.card (Fin (L + 1) × Fin 2) = 2 * (L + 1) := by
  simp [mul_comm]

theorem squareLadderGraph_adj_rung (L : ℕ) (x : Fin (L + 1)) :
    (squareLadderGraph L).Adj (x, 0) (x, 1) :=
  Or.inl ⟨rfl, by simp⟩

theorem squareLadderGraph_adj_leg (L x : ℕ) (hx : x + 1 < L + 1) (y : Fin 2) :
    (squareLadderGraph L).Adj (⟨x, by omega⟩, y) (⟨x + 1, hx⟩, y) :=
  Or.inr ⟨rfl, Or.inl rfl⟩

/-- Elementary 4-cycle around the $r$-th plaquette of `squareLadderGraph L`:
$(r, 0) \to (r, 1) \to (r + 1, 1) \to (r + 1, 0) \to (r, 0)$. -/
def plaquetteWalk (L : ℕ) (r : Fin L) :
    (squareLadderGraph L).Walk (⟨r.val, by omega⟩, 0) (⟨r.val, by omega⟩, 0) :=
  .cons (squareLadderGraph_adj_rung L ⟨r.val, by omega⟩)
    (.cons (squareLadderGraph_adj_leg L r.val (by omega) 1)
      (.cons (squareLadderGraph_adj_rung L ⟨r.val + 1, by omega⟩).symm
        (.cons (squareLadderGraph_adj_leg L r.val (by omega) 0).symm .nil)))

theorem plaquetteWalk_length (L : ℕ) (r : Fin L) :
    (plaquetteWalk L r).length = 4 :=
  rfl

theorem plaquetteWalk_isCycle (L : ℕ) (r : Fin L) :
    (plaquetteWalk L r).IsCycle := by
  simp [plaquetteWalk, Walk.isCycle_def, Walk.isTrail_def]

private def ladderBotPotentialAux (L : ℕ) (θ : U1Connection (squareLadderGraph L)) :
    ∀ x : ℕ, x < L + 1 → ℝ
  | 0, _ => 0
  | x + 1, hx =>
    ladderBotPotentialAux L θ x (by omega) - θ.phase (⟨x, by omega⟩, 0) (⟨x + 1, hx⟩, 0)

/-- A $U(1)$ connection on the $L$-plaquette square ladder is flux-free if and only if each of
the $L$ elementary plaquette fluxes vanishes modulo $2\pi$. -/
theorem squareLadderGraph_isFluxFree_iff (L : ℕ) (θ : U1Connection (squareLadderGraph L)) :
    θ.IsFluxFree ↔ ∀ r : Fin L, θ.loopFlux (plaquetteWalk L r) = 0 := by
  refine ⟨fun h r ↦ h _ (plaquetteWalk_isCycle L r), fun hplaq ↦ ?_⟩
  rw [U1Connection.isFluxFree_iff_exists_potential]
  let α : Fin (L + 1) × Fin 2 → ℝ := fun p ↦
    if p.2 = 0 then ladderBotPotentialAux L θ p.1.val p.1.isLt
    else ladderBotPotentialAux L θ p.1.val p.1.isLt - θ.phase (p.1, 0) (p.1, 1)
  have hrung : ∀ x : Fin (L + 1),
      (θ.phase (x, 0) (x, 1) : Real.Angle) = (α (x, 0) - α (x, 1) : Real.Angle) := by
    intro x
    simp [α]
  have hbot : ∀ (x : ℕ) (hx : x + 1 < L + 1),
      (θ.phase (⟨x, by omega⟩, 0) (⟨x + 1, hx⟩, 0) : Real.Angle) =
        (α (⟨x, by omega⟩, 0) - α (⟨x + 1, hx⟩, 0) : Real.Angle) := by
    intro x hx
    simp [α, ladderBotPotentialAux]
  have htop : ∀ (x : ℕ) (hx : x + 1 < L + 1),
      (θ.phase (⟨x, by omega⟩, 1) (⟨x + 1, hx⟩, 1) : Real.Angle) =
        (α (⟨x, by omega⟩, 1) - α (⟨x + 1, hx⟩, 1) : Real.Angle) := by
    intro x hx
    have hp := hplaq ⟨x, by omega⟩
    simp only [plaquetteWalk, U1Connection.loopFlux_def, U1Connection.walkPhase_cons,
      U1Connection.walkPhase_nil, add_zero,
      θ.skew (⟨x + 1, hx⟩, 1) (⟨x + 1, hx⟩, 0),
      θ.skew (⟨x + 1, hx⟩, 0) (⟨x, by omega⟩, 0),
      Real.Angle.coe_add, Real.Angle.coe_neg] at hp
    rw [hrung ⟨x, by omega⟩, hrung ⟨x + 1, hx⟩, hbot x hx] at hp
    calc
      (θ.phase (⟨x, by omega⟩, 1) (⟨x + 1, hx⟩, 1) : Real.Angle)
          = ((α (⟨x, by omega⟩, 0) - α (⟨x, by omega⟩, 1)) +
              ((θ.phase (⟨x, by omega⟩, 1) (⟨x + 1, hx⟩, 1) : Real.Angle) +
              (-(α (⟨x + 1, hx⟩, 0) - α (⟨x + 1, hx⟩, 1)) +
              -(α (⟨x, by omega⟩, 0) - α (⟨x + 1, hx⟩, 0))))) -
              (α (⟨x, by omega⟩, 0) - α (⟨x, by omega⟩, 1)) +
              (α (⟨x + 1, hx⟩, 0) - α (⟨x + 1, hx⟩, 1)) +
              (α (⟨x, by omega⟩, 0) - α (⟨x + 1, hx⟩, 0)) := by abel
      _ = α (⟨x, by omega⟩, 1) - α (⟨x + 1, hx⟩, 1) := by
            rw [hp]
            abel
  refine ⟨α, fun p q hadj ↦ ?_⟩
  change (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) at hadj
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases hadj with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · dsimp at hx hy
    subst hx
    rcases py with ⟨_ | _ | _, hpy⟩ <;> rcases qy with ⟨_ | _ | _, hqy⟩
    · exact False.elim (hy rfl)
    · exact hrung px
    · omega
    · have h0 : (⟨0, hqy⟩ : Fin 2) = 0 := rfl
      have h1 : (⟨1, hpy⟩ : Fin 2) = 1 := rfl
      rw [h0, h1, θ.skew, Real.Angle.coe_neg, hrung px]
      abel
    · exact False.elim (hy rfl)
    · omega
    · omega
    · omega
    · omega
  · dsimp at hx hy
    subst hy
    rcases py with ⟨_ | _ | _, hpy⟩
    · have hy0 : (⟨0, hpy⟩ : Fin 2) = 0 := rfl
      rw [hy0]
      rcases hx with h1 | h1
      · have hqx : qx = ⟨px.val + 1, by omega⟩ := Fin.ext h1.symm
        rw [hqx]
        exact hbot px.val (by omega)
      · have hpx : px = ⟨qx.val + 1, by omega⟩ := Fin.ext h1.symm
        rw [hpx, θ.skew, Real.Angle.coe_neg, hbot qx.val (by omega)]
        abel
    · have hy1 : (⟨1, hpy⟩ : Fin 2) = 1 := rfl
      rw [hy1]
      rcases hx with h1 | h1
      · have hqx : qx = ⟨px.val + 1, by omega⟩ := Fin.ext h1.symm
        rw [hqx]
        exact htop px.val (by omega)
      · have hpx : px = ⟨qx.val + 1, by omega⟩ := Fin.ext h1.symm
        rw [hpx, θ.skew, Real.Angle.coe_neg, htop qx.val (by omega)]
        abel
    · omega

/-- Directed top-leg flux step on `squareLadderGraph L`, equal to `W r` on $((r, 1), (r + 1, 1))$
and zero otherwise. -/
def topLegStep (L : ℕ) (W : Fin L → ℝ) (p q : Fin (L + 1) × Fin 2) : ℝ :=
  if h : p.2 = 1 ∧ q.2 = 1 ∧ p.1.val + 1 = q.1.val then W ⟨p.1.val, by omega⟩ else 0

/-- Square-ladder connection threading flux $W_r$ through the top leg $((r, 1), (r + 1, 1))$
of each plaquette $r \in \mathrm{Fin}\, L$ and zero on all rungs and bottom legs
(Section 6, line 511). -/
def topLegFluxConnection (L : ℕ) (W : Fin L → ℝ) : U1Connection (squareLadderGraph L) where
  phase p q := topLegStep L W p q - topLegStep L W q p
  skew _ _ := by ring

@[simp]
theorem topLegFluxConnection_phase (L : ℕ) (W : Fin L → ℝ) (p q : Fin (L + 1) × Fin 2) :
    (topLegFluxConnection L W).phase p q = topLegStep L W p q - topLegStep L W q p :=
  rfl

theorem topLegFluxConnection_loopFlux (L : ℕ) (W : Fin L → ℝ) (r : Fin L) :
    (topLegFluxConnection L W).loopFlux (plaquetteWalk L r) = (W r : Real.Angle) := by
  simp only [plaquetteWalk, U1Connection.loopFlux_def, U1Connection.walkPhase_cons,
    U1Connection.walkPhase_nil, topLegFluxConnection_phase, topLegStep]
  congr 1
  split_ifs <;> simp_all <;> omega

/-! ### 4. Joint Non-Vacuity & Concrete Frustrated Triangle Realizations -/

/-- Uniform triangular quantum rotor network on `ringGraph 3 (by decide)` with charging energy
$E_C$, Josephson coupling $E > 0$, and total triangle Wilson flux $W \pmod{2\pi}$. -/
def triangleRotorNetwork (E_C E W : ℝ) (hE : 0 < E) :
    RotorNetwork (ringGraph 3 (by decide)) where
  chargingEnergy := E_C
  gateCharge _ := 0
  coupling _ _ := E
  coupling_symm _ _ := rfl
  coupling_pos _ _ _ := hE
  connection := ringSingleEdgeConnection 3 (by decide) W

theorem triangleRotorNetwork_loopFlux (E_C E W : ℝ) (hE : 0 < E) :
    (triangleRotorNetwork E_C E W hE).connection.loopFlux (ringWalk 3 (by decide)) =
      (W : Real.Angle) := by
  have h1 : (ringSingleEdgeConnection 3 (by decide) W).walkPhase (ringWalk 3 (by decide)) = W := by
    simp [ringWalk, ringPrefixWalk, ringSingleEdgeConnection_phase]
  simp [triangleRotorNetwork, U1Connection.loopFlux_def, h1]

private theorem coe_pi_angle_ne_zero : (Real.pi : Real.Angle) ≠ 0 := by
  intro h
  have hcos := congrArg Real.Angle.cos h
  simp at hcos
  linarith

/-- Joint non-vacuity witness for the unfrustrated ($W = 0$) triangle rotor network:
sign-free in the charge basis, vanishing frustration rate $\Delta_0 = 0$, unit average sign
$\langle s \rangle = 1$, vanishing two-saddle profile, and unfrustrated classical $XY$ ground
state. -/
theorem unfrustratedTriangle_nonvacuous (E_C E : ℝ) (hE : 0 < E) (nMax : ℕ) (β : ℝ) :
    let R := triangleRotorNetwork E_C E 0 hE
    R.IsSignFree ∧
      R.frustrationRate nMax = 0 ∧
      R.averageSign nMax β = 1 ∧
      twoSaddleProfile 0 = 0 ∧
      ∃ φ : Fin 3 → ℝ, R.classicalXYEnergy φ = R.unfrustratedXYEnergy := by
  dsimp only
  have hflux : (triangleRotorNetwork E_C E 0 hE).connection.IsFluxFree := by
    rw [ringGraph_isFluxFree_iff (by decide), triangleRotorNetwork_loopFlux, Real.Angle.coe_zero]
  have hsign : (triangleRotorNetwork E_C E 0 hE).IsSignFree :=
    (RotorNetwork.gauge_sign_rule _).mpr hflux
  have hobs := RotorNetwork.frustrationRate_eq_zero_and_averageSign_eq_one_of_isFluxFree
    (triangleRotorNetwork E_C E 0 hE) nMax β hflux
  refine ⟨hsign, hobs.1, hobs.2, twoSaddleProfile_zero, ?_⟩
  exact (RotorNetwork.exists_classicalXY_eq_unfrustrated_iff_isSignFree _).mpr hsign

/-- Joint non-vacuity witness for the $\pi$-flux frustrated triangle rotor network:
not sign-free in the charge basis, maximal two-saddle interference profile
$(1 - \cos\pi)/2 = 1$, and strictly frustrated classical $XY$ energy for every phase
configuration. -/
theorem frustratedTriangle_nonvacuous (E_C E : ℝ) (hE : 0 < E) :
    let R := triangleRotorNetwork E_C E Real.pi hE
    ¬ R.IsSignFree ∧
      twoSaddleProfile Real.pi = 1 ∧
      ∀ φ : Fin 3 → ℝ, R.unfrustratedXYEnergy < R.classicalXYEnergy φ := by
  dsimp only
  have hnot_flux : ¬ (triangleRotorNetwork E_C E Real.pi hE).connection.IsFluxFree := by
    rw [ringGraph_isFluxFree_iff (by decide), triangleRotorNetwork_loopFlux]
    exact coe_pi_angle_ne_zero
  have hnot_sign : ¬ (triangleRotorNetwork E_C E Real.pi hE).IsSignFree := by
    rw [RotorNetwork.gauge_sign_rule]
    exact hnot_flux
  refine ⟨hnot_sign, twoSaddleProfile_pi, fun φ ↦ ?_⟩
  have hle := RotorNetwork.unfrustratedXYEnergy_le (triangleRotorNetwork E_C E Real.pi hE) φ
  refine lt_of_le_of_ne hle fun heq ↦ hnot_sign ?_
  exact (RotorNetwork.exists_classicalXY_eq_unfrustrated_iff_isSignFree _).mp ⟨φ, heq.symm⟩

/-- Concrete time-reversal-symmetric uniform slave-rotor Hubbard model on the triangle
`ringGraph 3 (by decide)` ($U = 8$, $t = 1$, $Q^f_{ij} = 1$, $a_{ij} = 0$,
Section 4.1 lines 385–386). -/
noncomputable def uniformTriangleSlaveRotor : SlaveRotorModel (ringGraph 3 (by decide)) where
  hubbardU := 8
  hopping _ _ := 1
  hopping_symm _ _ := rfl
  hopping_pos _ _ _ := zero_lt_one
  spinonBond _ _ := 1
  spinonBond_herm _ _ := by simp
  spinonBond_ne_zero _ _ _ := one_ne_zero
  emergentGauge := 0

/-- Concrete chiral spin-liquid slave-rotor Hubbard model on the triangle
`ringGraph 3 (by decide)` ($U = 8$, $t = 1$, $Q^f_{01} = Q^f_{12} = Q^f_{20} = e^{i\pi/3}$,
$a_{ij} = 0$, yielding scalar spin chirality flux $W_\triangle = \pi$ and a non-sign-free
charge sector, Section 4.1 lines 386–390). -/
noncomputable def chiralTriangleSlaveRotor : SlaveRotorModel (ringGraph 3 (by decide)) where
  hubbardU := 8
  hopping _ _ := 1
  hopping_symm _ _ := rfl
  hopping_pos _ _ _ := zero_lt_one
  spinonBond u v :=
    if (u.val + 1) % 3 = v.val then Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
    else if (v.val + 1) % 3 = u.val then Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
    else 1
  spinonBond_herm u v := by
    by_cases h1 : (v.val + 1) % 3 = u.val
    · have h2 : ¬((u.val + 1) % 3 = v.val) := by
        fin_cases u <;> fin_cases v <;> simp at h1 ⊢
      simp [h1, h2, ← Complex.exp_conj, map_ofNat]
    · by_cases h2 : (u.val + 1) % 3 = v.val
      · simp [h1, h2, ← Complex.exp_conj, map_ofNat]
      · simp [h1, h2]
  spinonBond_ne_zero _ _ _ := by
    split_ifs
    · exact Complex.exp_ne_zero _
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  emergentGauge := 0

@[simp]
theorem chiralTriangleSlaveRotor_spinonBond (u v : Fin 3) :
    chiralTriangleSlaveRotor.spinonBond u v =
      if (u.val + 1) % 3 = v.val then Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
      else if (v.val + 1) % 3 = u.val then Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
      else 1 :=
  rfl

@[simp]
theorem chiralTriangleSlaveRotor_emergentGauge :
    chiralTriangleSlaveRotor.emergentGauge = 0 :=
  rfl

theorem uniformTriangleSlaveRotor_isSignFree :
    uniformTriangleSlaveRotor.toRotorNetwork.IsSignFree :=
  SlaveRotorModel.isSignFree_of_uniform_real_pos _ (fun _ _ _ ↦ ⟨rfl, zero_lt_one⟩) rfl

theorem chiralTriangleSlaveRotor_not_isSignFree :
    ¬ chiralTriangleSlaveRotor.toRotorNetwork.IsSignFree := by
  rw [SlaveRotorModel.isSignFree_iff_isFluxFree, ringGraph_isFluxFree_iff (by decide)]
  have harg_pos :
      Complex.arg (Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))) = Real.pi / 3 := by
    rw [mul_comm, Complex.arg_exp_mul_I]
    exact toIocMod_eq_self (by positivity) |>.mpr ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  have hflux :
      chiralTriangleSlaveRotor.effectiveConnection.loopFlux (ringWalk 3 (by decide)) =
        (Real.pi : Real.Angle) := by
    have hadj01 : (ringGraph 3 (by decide)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      ringGraph_adj_succ (by decide) 0 (by decide)
    have hadj12 : (ringGraph 3 (by decide)).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
      ringGraph_adj_succ (by decide) 1 (by decide)
    have hadj20 : (ringGraph 3 (by decide)).Adj ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      ringGraph_adj_last_zero (by decide)
    have he01 := chiralTriangleSlaveRotor.effectiveConnection_phase_angle hadj01
    have he12 := chiralTriangleSlaveRotor.effectiveConnection_phase_angle hadj12
    have he20 := chiralTriangleSlaveRotor.effectiveConnection_phase_angle hadj20
    have hb01 : chiralTriangleSlaveRotor.spinonBond ⟨0, by decide⟩ ⟨1, by decide⟩ =
        Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
      simp [chiralTriangleSlaveRotor_spinonBond]
    have hb12 : chiralTriangleSlaveRotor.spinonBond ⟨1, by decide⟩ ⟨2, by decide⟩ =
        Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
      simp [chiralTriangleSlaveRotor_spinonBond]
    have hb20 : chiralTriangleSlaveRotor.spinonBond ⟨2, by decide⟩ ⟨0, by decide⟩ =
        Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
      simp [chiralTriangleSlaveRotor_spinonBond]
    simp only [ringWalk, ringPrefixWalk, U1Connection.loopFlux_def, U1Connection.walkPhase_append,
      U1Connection.walkPhase_cons, U1Connection.walkPhase_nil, add_zero, Real.Angle.coe_add]
    have h01' : (⟨0 + 1, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := rfl
    have h12' : (⟨1 + 1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
    have h20' : (⟨3 - 1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
    rw [h01', h12', h20', he01, he12, he20, hb01, hb12, hb20, harg_pos]
    simp only [chiralTriangleSlaveRotor_emergentGauge, U1Connection.zero_phase, Real.Angle.coe_zero,
      zero_add, add_zero]
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]
    congr 1
    ring
  rw [hflux]
  exact coe_pi_angle_ne_zero

end Papers.arxiv_2609_18969
