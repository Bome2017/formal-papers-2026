module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Bridging `PlanarMap` to `IsWagnerPlanar` and Planarity of 2-Switches

This module provides:
1. `PlanarMap.toPlanarRotation` and `PlanarMap.isWagnerPlanar`: every connected combinatorial
   planar map (`SimpleGraph.PlanarMap G`) with at least one dart is Wagner planar
   (`G.IsWagnerPlanar`).
2. `twoSwitchGraph`: the 2-switch of two disjoint graphs `G₁, G₂` replacing edges `{u₁, v₁}` and
   `{u₂, v₂}` by `{u₁, v₂}` and `{u₂, v₁}`.
3. `exists_planarMap_twoSwitch`: 2-switching two non-bridge edges between two finite planar maps
   yields a genus-`0` planar map (`SimpleGraph.PlanarMap`), proved via two applications of
   `TauCeti.orbitCount_swap_mul_of_not_sameCycle`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Converting `SimpleGraph.PlanarMap` to `PlanarRotation` and `IsWagnerPlanar` -/

/-- Convert a `SimpleGraph.PlanarMap G` into a `SimpleGraph.PlanarRotation G`. -/
@[expose]
def planarMapToPlanarRotation {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) :
    PlanarRotation G where
  rot := M.rot
  fst_rot := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  euler_eq_two := by
    have hrev : dartRev G = G.dartSymmPerm := Equiv.ext fun _ ↦ rfl
    rw [hrev]
    exact M.euler_eq_two

/-- Every finite connected graph admitting a `SimpleGraph.PlanarMap` with at least one dart is
Wagner planar (`G.IsWagnerPlanar`). -/
theorem planarMap_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) (hne : Nonempty G.Dart) :
    G.IsWagnerPlanar :=
  (planarMapToPlanarRotation M).isWagnerPlanar hconn hne

/-! ### 2. The 2-Switch Graph and Planarity Preservation -/

/-- The 2-switch of two graphs `G₁` on `V₁` and `G₂` on `V₂` along edges `{u₁, v₁} ∈ E(G₁)` and
`{u₂, v₂} ∈ E(G₂)`: removes `s(u₁, v₁)` and `s(u₂, v₂)` from the disjoint union and adds
`s(.inl u₁, .inr v₂)` and `s(.inr u₂, .inl v₁)`. -/
@[expose]
def twoSwitchGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl a, .inl b => G₁.Adj a b ∧ s(a, b) ≠ s(u₁, v₁)
    | .inr a, .inr b => G₂.Adj a b ∧ s(a, b) ≠ s(u₂, v₂)
    | .inl a, .inr b => (a = u₁ ∧ b = v₂) ∨ (a = v₁ ∧ b = u₂)
    | .inr a, .inl b => (a = v₂ ∧ b = u₁) ∨ (a = u₂ ∧ b = v₁)
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact ⟨h.1.symm, fun heq ↦ h.2 (by rwa [Sym2.eq_swap] at heq)⟩
    · exact h.imp (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩)
    · exact h.imp (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩)
    · exact ⟨h.1.symm, fun heq ↦ h.2 (by rwa [Sym2.eq_swap] at heq)⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G₁.loopless.irrefl _ h.1
    · exact G₂.loopless.irrefl _ h.1⟩

/-- If removing `d₁.edge` from `G₁` and `d₂.edge` from `G₂` leaves both connected, then
`twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd` is connected. -/
theorem twoSwitchGraph_connected {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (d₁ : G₁.Dart) (d₂ : G₂.Dart)
    (hconn_del₁ : (G₁.deleteEdges {d₁.edge}).Connected)
    (hconn_del₂ : (G₂.deleteEdges {d₂.edge}).Connected) :
    (twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd).Connected := by
  let H := twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd
  have h1_reach : ∀ a b : V₁, H.Reachable (.inl a) (.inl b) := fun a b ↦ by
    obtain ⟨p⟩ := hconn_del₁.preconnected a b
    exact ⟨p.map ⟨Sum.inl, fun h ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff] at h
      exact ⟨h.1, h.2⟩⟩⟩
  have h2_reach : ∀ a b : V₂, H.Reachable (.inr a) (.inr b) := fun a b ↦ by
    obtain ⟨p⟩ := hconn_del₂.preconnected a b
    exact ⟨p.map ⟨Sum.inr, fun h ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff] at h
      exact ⟨h.1, h.2⟩⟩⟩
  have hbridge : H.Reachable (.inl d₁.fst) (.inr d₂.snd) :=
    Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl d₁.fst⟩
  rcases x with a | a <;> rcases y with b | b
  · exact h1_reach a b
  · exact (h1_reach a d₁.fst).trans (hbridge.trans (h2_reach d₂.snd b))
  · exact (h2_reach a d₂.snd).trans (hbridge.symm.trans (h1_reach d₁.fst b))
  · exact h2_reach a b

/-- **Planarity of 2-Switches**: if `M₁ : PlanarMap G₁` and `M₂ : PlanarMap G₂` are finite genus-0
planar maps and `d₁`, `d₂` are non-bridge edges (`¬ Mᵢ.SameFace dᵢ dᵢ.symm`), then
`twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd` admits a `SimpleGraph.PlanarMap`. -/
theorem exists_planarMap_twoSwitch {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (M₁ : PlanarMap G₁) (M₂ : PlanarMap G₂)
    (d₁ : G₁.Dart) (d₂ : G₂.Dart)
    (hnb₁ : ¬ M₁.SameFace d₁ d₁.symm) :
    Nonempty (PlanarMap (twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd)) := by
  classical
  let H := twoSwitchGraph G₁ G₂ d₁.fst d₁.snd d₂.fst d₂.snd
  have _ : Finite G₁.Dart := M₁.finite_dart
  have _ : Finite G₂.Dart := M₂.finite_dart
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let h1 : H.Dart := ⟨(.inl d₁.fst, .inr d₂.snd), Or.inl ⟨rfl, rfl⟩⟩
  let h1' : H.Dart := ⟨(.inl d₁.snd, .inr d₂.fst), Or.inr ⟨rfl, rfl⟩⟩
  let h2 : H.Dart := ⟨(.inr d₂.fst, .inl d₁.snd), Or.inr ⟨rfl, rfl⟩⟩
  let h2' : H.Dart := ⟨(.inr d₂.snd, .inl d₁.fst), Or.inl ⟨rfl, rfl⟩⟩
  have hd1_ne : d₁.fst ≠ d₁.snd := d₁.adj.ne
  have hd2_ne : d₂.fst ≠ d₂.snd := d₂.adj.ne
  let toH : G₁.Dart ⊕ G₂.Dart → H.Dart
    | .inl d =>
      if h : d = d₁ then h1
      else if h' : d = d₁.symm then h1'
      else ⟨(.inl d.fst, .inl d.snd), ⟨d.adj, fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h (Dart.ext _ _ (Prod.ext ha hb))
        · exact h' (Dart.ext _ _ (Prod.ext ha hb))⟩⟩
    | .inr d =>
      if h : d = d₂ then h2
      else if h' : d = d₂.symm then h2'
      else ⟨(.inr d.fst, .inr d.snd), ⟨d.adj, fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h (Dart.ext _ _ (Prod.ext ha hb))
        · exact h' (Dart.ext _ _ (Prod.ext ha hb))⟩⟩
  let fromH : H.Dart → G₁.Dart ⊕ G₂.Dart
    | ⟨(.inl a, .inl b), hadj⟩ => .inl ⟨(a, b), hadj.1⟩
    | ⟨(.inr a, .inr b), hadj⟩ => .inr ⟨(a, b), hadj.1⟩
    | ⟨(.inl a, .inr b), _⟩ => if a = d₁.fst ∧ b = d₂.snd then .inl d₁ else .inl d₁.symm
    | ⟨(.inr a, .inl b), _⟩ => if a = d₂.snd ∧ b = d₁.fst then .inr d₂.symm else .inr d₂
  have hleft : Function.LeftInverse fromH toH := by
    intro x
    cases x with
    | inl d =>
      dsimp only [toH]
      split_ifs with c1 c2
      · subst c1; simp [fromH, h1]
      · subst c2; simp [fromH, h1', hd1_ne.symm]
      · rfl
    | inr d =>
      dsimp only [toH]
      split_ifs with c1 c2
      · subst c1; simp [fromH, h2, hd2_ne]
      · subst c2; simp [fromH, h2']
      · rfl
  have hright : Function.RightInverse fromH toH := by
    intro d
    rcases d with ⟨⟨a | a, b | b⟩, hadj⟩
    · dsimp only [fromH, toH]
      have hn1 : (⟨(a, b), hadj.1⟩ : G₁.Dart) ≠ d₁ := fun h ↦ by
        have h1 : a = d₁.fst := congrArg (fun x : G₁.Dart ↦ x.fst) h
        have h2 : b = d₁.snd := congrArg (fun x : G₁.Dart ↦ x.snd) h
        exact hadj.2 (by rw [h1, h2])
      have hn2 : (⟨(a, b), hadj.1⟩ : G₁.Dart) ≠ d₁.symm := fun h ↦ by
        have h1 : a = d₁.snd := congrArg (fun x : G₁.Dart ↦ x.fst) h
        have h2 : b = d₁.fst := congrArg (fun x : G₁.Dart ↦ x.snd) h
        exact hadj.2 (by rw [h1, h2, Sym2.eq_swap])
      simp [hn1, hn2]
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [fromH, toH, h1]
      · have hs : d₁.symm ≠ d₁ := d₁.symm_ne
        simp [fromH, toH, hd1_ne.symm, hs, h1']
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hs : d₂.symm ≠ d₂ := d₂.symm_ne
        simp [fromH, toH, hs, h2']
      · simp [fromH, toH, hd2_ne, h2]
    · dsimp only [fromH, toH]
      have hn1 : (⟨(a, b), hadj.1⟩ : G₂.Dart) ≠ d₂ := fun h ↦ by
        have h1 : a = d₂.fst := congrArg (fun x : G₂.Dart ↦ x.fst) h
        have h2 : b = d₂.snd := congrArg (fun x : G₂.Dart ↦ x.snd) h
        exact hadj.2 (by rw [h1, h2])
      have hn2 : (⟨(a, b), hadj.1⟩ : G₂.Dart) ≠ d₂.symm := fun h ↦ by
        have h1 : a = d₂.snd := congrArg (fun x : G₂.Dart ↦ x.fst) h
        have h2 : b = d₂.fst := congrArg (fun x : G₂.Dart ↦ x.snd) h
        exact hadj.2 (by rw [h1, h2, Sym2.eq_swap])
      simp [hn1, hn2]
  let ψ : G₁.Dart ⊕ G₂.Dart ≃ H.Dart := ⟨toH, fromH, hleft, hright⟩
  have hψ_fst : ∀ x : G₁.Dart ⊕ G₂.Dart,
      (ψ x).fst = x.elim (fun d ↦ Sum.inl d.fst) (fun d ↦ Sum.inr d.fst) := by
    intro x
    cases x with
    | inl d =>
      change (toH (.inl d)).fst = .inl d.fst
      dsimp only [toH]
      split_ifs with c1 c2
      · subst c1; rfl
      · subst c2; rfl
      · rfl
    | inr d =>
      change (toH (.inr d)).fst = .inr d.fst
      dsimp only [toH]
      split_ifs with c1 c2
      · subst c1; rfl
      · subst c2; rfl
      · rfl
  let ρ₀ : Equiv.Perm (G₁.Dart ⊕ G₂.Dart) := M₁.rot.sumCongr M₂.rot
  let α₀ : Equiv.Perm (G₁.Dart ⊕ G₂.Dart) := G₁.dartSymmPerm.sumCongr G₂.dartSymmPerm
  let rotH : Equiv.Perm H.Dart := ψ.permCongr ρ₀
  have hrotH_fst : ∀ d : H.Dart, (rotH d).fst = d.fst := by
    intro d
    rw [Equiv.permCongr_apply, hψ_fst]
    have h1 : ∀ x : G₁.Dart ⊕ G₂.Dart,
        (ρ₀ x).elim (fun e ↦ Sum.inl e.fst) (fun e ↦ Sum.inr e.fst) =
          x.elim (fun e ↦ Sum.inl e.fst) (fun e ↦ Sum.inr e.fst) := by
      rintro (e | e)
      · exact congrArg Sum.inl (M₁.rot_fst e)
      · exact congrArg Sum.inr (M₂.rot_fst e)
    rw [h1, ← hψ_fst, ψ.apply_symm_apply]
  have hrotH_sc : ∀ a b : H.Dart, a.fst = b.fst → rotH.SameCycle a b := by
    intro a b hfst
    have hf : (ψ.symm a).elim (fun e ↦ Sum.inl e.fst) (fun e ↦ Sum.inr e.fst) =
        (ψ.symm b).elim (fun e ↦ Sum.inl e.fst) (fun e ↦ Sum.inr e.fst) := by
      rw [← hψ_fst, ← hψ_fst, ψ.apply_symm_apply, ψ.apply_symm_apply, hfst]
    have hsc0 : ρ₀.SameCycle (ψ.symm a) (ψ.symm b) := by
      rcases hx : ψ.symm a with e₁ | e₁ <;> rcases hy : ψ.symm b with e₂ | e₂
      · rw [hx, hy] at hf
        exact sameCycle_sumCongr_inl.mpr (M₁.sameCycle_of_fst_eq e₁ e₂ (Sum.inl.inj hf))
      · rw [hx, hy] at hf; exact (Sum.inl_ne_inr hf).elim
      · rw [hx, hy] at hf; exact (Sum.inr_ne_inl hf).elim
      · rw [hx, hy] at hf
        exact sameCycle_sumCongr_inr.mpr (M₂.sameCycle_of_fst_eq e₁ e₂ (Sum.inr.inj hf))
    rcases hsc0 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpow : rotH ^ k = ψ.permCongr (ρ₀ ^ k) :=
      (map_zpow (Equiv.permCongrHom ψ) ρ₀ k).symm
    rw [hpow, Equiv.permCongr_apply, hk, ψ.apply_symm_apply]
  -- Compute `αH := ψ.symm.permCongr H.dartSymmPerm` as two swaps times `α₀`:
  let sw1 : Equiv.Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (.inl d₁) (.inr d₂)
  let sw2 : Equiv.Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (.inl d₁.symm) (.inr d₂.symm)
  have hαH : ψ.symm.permCongr H.dartSymmPerm = sw1 * sw2 * α₀ := by
    apply Equiv.ext; intro x
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply,
      SimpleGraph.dartSymmPerm_apply]
    cases x with
    | inl d =>
      by_cases c1 : d = d₁
      · rw [c1]
        have hψ1 : ψ (.inl d₁) = h1 := by simp [ψ, toH]
        have hsym : h1.symm = h2' := rfl
        have h2 : ψ.symm h2' = .inr d₂.symm := by simp [ψ, fromH, h2']
        rw [hψ1, hsym, h2]
        have hα : α₀ (.inl d₁) = .inl d₁.symm := rfl
        rw [hα]
        dsimp only [sw1, sw2]
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ d₂.symm_ne (Sum.inr.inj h))]
      · by_cases c2 : d = d₁.symm
        · rw [c2]
          have hψ1 : ψ (.inl d₁.symm) = h1' := by simp [ψ, toH, d₁.symm_ne]
          have hsym : h1'.symm = h2 := rfl
          have h2 : ψ.symm h2 = .inr d₂ := by simp [ψ, fromH, h2, hd2_ne]
          rw [hψ1, hsym, h2]
          have hα : α₀ (.inl d₁.symm) = .inl d₁ := by
            change Sum.inl d₁.symm.symm = Sum.inl d₁; simp
          rw [hα]
          dsimp only [sw1, sw2]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ d₁.symm_ne.symm (Sum.inl.inj h)) Sum.inl_ne_inr,
            Equiv.swap_apply_left]
        · have hlhs : ψ.symm (ψ (.inl d)).symm = .inl d.symm := by
            simp only [ψ, toH, c1, c2, ↓reduceDIte, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; rfl
          rw [hlhs]
          have hα : α₀ (.inl d) = .inl d.symm := rfl
          rw [hα]
          have hn1 : d.symm ≠ d₁ := fun h ↦ c2 (by rw [← h, Dart.symm_symm])
          have hn2 : d.symm ≠ d₁.symm := fun h ↦ c1 (by
            have := congrArg Dart.symm h; simpa using this)
          simp [sw1, sw2, Equiv.swap_apply_of_ne_of_ne, hn1, hn2]
    | inr d =>
      by_cases c1 : d = d₂
      · rw [c1]
        have hψ1 : ψ (.inr d₂) = h2 := by simp [ψ, toH]
        have hsym : h2.symm = h1' := rfl
        have h2 : ψ.symm h1' = .inl d₁.symm := by simp [ψ, fromH, h1', hd1_ne.symm]
        rw [hψ1, hsym, h2]
        have hα : α₀ (.inr d₂) = .inr d₂.symm := rfl
        rw [hα]
        dsimp only [sw1, sw2]
        rw [Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ d₁.symm_ne (Sum.inl.inj h)) Sum.inl_ne_inr]
      · by_cases c2 : d = d₂.symm
        · rw [c2]
          have hψd : ψ (.inr d₂.symm) = h2' := by simp [ψ, toH, d₂.symm_ne]
          have hsym : h2'.symm = h1 := rfl
          have h2 : ψ.symm h1 = .inl d₁ := by simp [ψ, fromH, h1]
          rw [hψd, hsym, h2]
          have hα : α₀ (.inr d₂.symm) = .inr d₂ := by
            change Sum.inr d₂.symm.symm = Sum.inr d₂; simp
          rw [hα]
          dsimp only [sw1, sw2]
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ d₂.symm_ne.symm (Sum.inr.inj h)),
            Equiv.swap_apply_right]
        · have hlhs : ψ.symm (ψ (.inr d)).symm = .inr d.symm := by
            simp only [ψ, toH, c1, c2, ↓reduceDIte, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; rfl
          rw [hlhs]
          have hα : α₀ (.inr d) = .inr d.symm := rfl
          rw [hα]
          have hn1 : d.symm ≠ d₂ := fun h ↦ c2 (by rw [← h, Dart.symm_symm])
          have hn2 : d.symm ≠ d₂.symm := fun h ↦ c1 (by
            have := congrArg Dart.symm h; simpa using this)
          simp [sw1, sw2, Equiv.swap_apply_of_ne_of_ne, hn1, hn2]
  -- Now count the face orbits of `H.dartSymmPerm * rotH`:
  let φ₀ : Equiv.Perm (G₁.Dart ⊕ G₂.Dart) := α₀ * ρ₀
  have hφ₀_eq : φ₀ = (G₁.dartSymmPerm * M₁.rot).sumCongr (G₂.dartSymmPerm * M₂.rot) := by
    ext (d | d) <;> rfl
  have hconj_face : ψ.symm.permCongr (H.dartSymmPerm * rotH) = sw1 * (sw2 * φ₀) := by
    rw [Equiv.permCongr_mul, hαH]
    have hρ : ψ.symm.permCongr rotH = ρ₀ := by
      apply Equiv.ext; intro x; simp [rotH]
    rw [hρ, mul_assoc, mul_assoc]
  have hnot1 : ¬ φ₀.SameCycle (.inl d₁.symm) (.inr d₂.symm) := by
    rw [hφ₀_eq]
    exact not_sameCycle_sumCongr_inl_inr _ _ d₁.symm d₂.symm
  have hnot_d1 : ¬ (G₁.dartSymmPerm * M₁.rot).SameCycle d₁ d₁.symm := by
    intro hsc
    have hconj1 : G₁.dartSymmPerm.permCongr M₁.facePerm = G₁.dartSymmPerm * M₁.rot := by
      apply Equiv.ext; intro d
      change (M₁.rot d.symm.symm).symm = (M₁.rot d).symm
      simp
    rcases hsc with ⟨k, hk⟩
    have hpow : (G₁.dartSymmPerm * M₁.rot) ^ k = G₁.dartSymmPerm.permCongr (M₁.facePerm ^ k) := by
      rw [← hconj1]; exact (map_zpow (Equiv.permCongrHom G₁.dartSymmPerm) M₁.facePerm k).symm
    rw [hpow, Equiv.permCongr_apply] at hk
    have hsym : (M₁.facePerm ^ k) d₁.symm = d₁ := by
      have h1 := congrArg G₁.dartSymmPerm hk
      change (M₁.facePerm ^ k) d₁.symm = d₁.symm.symm at h1
      simpa using h1
    exact hnb₁ (Equiv.Perm.SameCycle.symm ⟨k, hsym⟩)
  have hnot2 : ¬ (sw2 * φ₀).SameCycle (.inl d₁) (.inr d₂) := by
    have hpow_eq : ∀ n : ℕ, ((sw2 * φ₀) ^ n) (.inl d₁) = (φ₀ ^ n) (.inl d₁) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
        have hstep : φ₀ ((φ₀ ^ n) (.inl d₁)) = (φ₀ ^ (n + 1)) (.inl d₁) := by
          rw [pow_succ']; rfl
        rw [hstep]
        have hpow_inl : (φ₀ ^ (n + 1)) (.inl d₁) =
            .inl (((G₁.dartSymmPerm * M₁.rot) ^ (n + 1)) d₁) := by
          have hz := sumCongr_zpow (G₁.dartSymmPerm * M₁.rot) (G₂.dartSymmPerm * M₂.rot) (n + 1 : ℕ)
          rw [zpow_natCast, zpow_natCast, zpow_natCast] at hz
          rw [hφ₀_eq, hz]; rfl
        rw [hpow_inl]
        have hne1 : ((G₁.dartSymmPerm * M₁.rot) ^ (n + 1)) d₁ ≠ d₁.symm := fun h ↦
          hnot_d1 ⟨(n + 1 : ℕ), by rw [zpow_natCast]; exact h⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne1 (Sum.inl.inj h)) Sum.inl_ne_inr
    intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    rw [hpow_eq n] at hn
    exact not_sameCycle_sumCongr_inl_inr (G₁.dartSymmPerm * M₁.rot) (G₂.dartSymmPerm * M₂.rot)
      d₁ d₂ (hφ₀_eq ▸ ⟨(n : ℕ), by rw [zpow_natCast]; exact hn⟩)
  have horb1 : TauCeti.orbitCount (sw2 * φ₀) + 1 = TauCeti.orbitCount φ₀ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot1
  have horb2 : TauCeti.orbitCount (sw1 * (sw2 * φ₀)) + 1 = TauCeti.orbitCount (sw2 * φ₀) :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot2
  have horb_face :
      TauCeti.orbitCount (H.dartSymmPerm * rotH) + 2 =
        TauCeti.orbitCount (G₁.dartSymmPerm * M₁.rot) +
          TauCeti.orbitCount (G₂.dartSymmPerm * M₂.rot) := by
    rw [← Equiv.orbitCount_permCongr ψ.symm (H.dartSymmPerm * rotH), hconj_face]
    have hφ0_cnt : TauCeti.orbitCount φ₀ =
        TauCeti.orbitCount (G₁.dartSymmPerm * M₁.rot) +
          TauCeti.orbitCount (G₂.dartSymmPerm * M₂.rot) := by
      rw [hφ₀_eq, orbitCount_sumCongr]
    omega
  have horb_rot :
      TauCeti.orbitCount rotH = TauCeti.orbitCount M₁.rot + TauCeti.orbitCount M₂.rot := by
    rw [show rotH = ψ.permCongr ρ₀ from rfl, Equiv.orbitCount_permCongr, orbitCount_sumCongr]
  have hcard_dart : Nat.card H.Dart = Nat.card G₁.Dart + Nat.card G₂.Dart := by
    rw [← Nat.card_congr ψ, Nat.card_sum]
  have horb_symm :
      TauCeti.orbitCount H.dartSymmPerm =
        TauCeti.orbitCount G₁.dartSymmPerm + TauCeti.orbitCount G₂.dartSymmPerm := by
    have hH := H.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    have h1 := G₁.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    have h2 := G₂.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    omega
  refine ⟨{
    rot := rotH
    rot_fst := hrotH_fst
    sameCycle_of_fst_eq := hrotH_sc
    euler_eq_two := by
      change (TauCeti.orbitCount rotH : ℤ) + TauCeti.orbitCount H.dartSymmPerm +
        TauCeti.orbitCount (H.dartSymmPerm * rotH) = (Nat.card H.Dart : ℤ) + 2
      have he1 := M₁.euler_eq_two
      have he2 := M₂.euler_eq_two
      omega
  }⟩

end Papers.arxiv_2607_13677
