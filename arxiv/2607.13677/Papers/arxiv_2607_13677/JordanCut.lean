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

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Combinatorial Jordan Curve Theorem on Planar Maps

Proves the discrete Jordan Curve Theorem for any simple cycle `C` (`IsSimpleCycleList G C`) in a
finite connected combinatorial planar map `M : SimpleGraph.PlanarMap G` by cutting the rotation
system along `C`:

- Cutting duplicates the `k = C.length` cycle vertices and `k` cycle edges into Left (`false`) and
  Right (`true`) boundaries, creating `2` new boundary faces while preserving all original faces.
- The cut ribbon graph has dart Euler characteristic `(V + k) - (E + k) + (F + 2) = 4`.
- By `TauCeti.dartEulerChar_le_two_mul_orbits`, the cut ribbon graph has at least `2` connected
  components; since every dart reaches one of the `2` boundary cycles, it has **exact `2`
  components** (`false` = Left, `true` = Right).

## Main results

- `JordanPartition`: packaged 2-coloring of faces (`faceSide : Face M → Bool`) and off-cycle
  vertices (`vertSide : {v : V // v ∉ C} → Bool`) of a connected planar map `M` along a simple
  cycle `C`.
- `exists_jordanPartition`: every simple cycle `C` in a finite connected `PlanarMap G` admits a
  `JordanPartition M C` separating Left and Right faces across `C`, agreeing across non-cycle
  edges, agreeing at off-cycle vertices and incident faces, and disconnecting Left off-cycle
  vertices from Right off-cycle vertices in `G - C`.
- `faceColor_sub_const_of_same_boundary`: uniqueness (up to global flip) of `ZMod 2` face
  colorings with a given cycle boundary.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Cyclic Index Helpers on `Fin k` -/

section CycleIndices

private def cNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

private def cPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩

private lemma cNext_cPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : cNext hk (cPrev hk i) = i := by
  apply Fin.ext; dsimp [cNext, cPrev]
  rw [Nat.add_mod ((i.1 + k - 1) % k) 1, Nat.mod_mod, ← Nat.add_mod]
  have h : i.1 + k - 1 + 1 = i.1 + k := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma cPrev_cNext {k : ℕ} (hk : 0 < k) (i : Fin k) : cPrev hk (cNext hk i) = i := by
  apply Fin.ext; dsimp [cNext, cPrev]
  by_cases hi : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + k - 1 = i.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have h1 : i.1 + 1 = k := by omega
    rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cNext (by omega) i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [cNext] at hv
  by_cases hi : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have h1 : i.1 + 1 = k := by omega
    rw [h1, Nat.mod_self] at hv; omega

private lemma cNext_cNext_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cNext (by omega) (cNext (by omega) i) ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [cNext] at hv
  rw [Nat.add_mod ((i.1 + 1) % k) 1, Nat.mod_mod, ← Nat.add_mod] at hv
  by_cases h2 : i.1 + 2 < k
  · rw [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.mod_eq_of_lt h2] at hv; omega
  · have hmod : (i.1 + 1 + 1) % k = i.1 + 2 - k := by
      have h1 : (i.1 + 1 + 1) % k = (i.1 + 2 - k + k) % k := congrArg (· % k) (by omega)
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hv; omega

private lemma perm_pow_apply {α : Type*} (f : Equiv.Perm α) (n : ℕ) (x : α) :
    (f ^ n) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private def cNextPerm {k : ℕ} (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun := cNext hk
  invFun := cPrev hk
  left_inv := cPrev_cNext hk
  right_inv := cNext_cPrev hk

private lemma cNextPerm_sameCycle {k : ℕ} (hk : 0 < k) (i j : Fin k) :
    (cNextPerm hk).SameCycle i j := by
  have hpow : ∀ (m : ℕ) (a : Fin k), ((cNextPerm hk) ^ m) a =
      ⟨(a.1 + m) % k, Nat.mod_lt _ hk⟩ := by
    intro m; induction m with
    | zero => intro a; apply Fin.ext; simp [Nat.mod_eq_of_lt a.2]
    | succ m ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Fin.ext; dsimp [cNextPerm, cNext]
      rw [Nat.add_mod ((a.1 + m) % k) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  refine ⟨((j.1 + k - i.1) % k : ℕ), ?_⟩
  rw [zpow_natCast, hpow]
  apply Fin.ext; dsimp only
  rw [Nat.add_mod i.1 ((j.1 + k - i.1) % k), Nat.mod_mod, ← Nat.add_mod,
    show i.1 + (j.1 + k - i.1) = j.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma orbitCount_cNextPerm {k : ℕ} (hk : 0 < k) :
    TauCeti.orbitCount (cNextPerm hk) = 1 := by
  rw [TauCeti.orbitCount_def]
  have hsub : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (cNextPerm hk))) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun i j ↦ Quotient.sound (cNextPerm_sameCycle hk i j)⟩
  have hne : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (cNextPerm hk))) :=
    ⟨⟦⟨0, hk⟩⟧⟩
  exact Nat.card_unique

private lemma orbitCount_cNextPerm_inv {k : ℕ} (hk : 0 < k) :
    TauCeti.orbitCount (cNextPerm hk)⁻¹ = 1 := by
  rw [TauCeti.orbitCount_def]
  have hsc : ∀ i j : Fin k, (cNextPerm hk)⁻¹.SameCycle i j := fun i j ↦ by
    obtain ⟨z, hz⟩ := cNextPerm_sameCycle hk i j
    exact ⟨-z, by rw [inv_zpow', neg_neg]; exact hz⟩
  have hsub : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (cNextPerm hk)⁻¹)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun i j ↦ Quotient.sound (hsc i j)⟩
  have hne : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (cNextPerm hk)⁻¹)) :=
    ⟨⟦⟨0, hk⟩⟧⟩
  exact Nat.card_unique

end CycleIndices

/-! ### 2. Public Interface: `JordanPartition` -/

section JordanInterface

/-- A combinatorial Jordan partition of a planar map `M : PlanarMap G` induced by a simple cycle
`C` in `G`: assigns a side (`false` = Left, `true` = Right) to every face of `M` and every
off-cycle vertex `v ∉ C`. -/
structure JordanPartition {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) (C : List V) where
  /-- Side of each face of `M`. -/
  faceSide : Face M → Bool
  /-- Side of each vertex of `G` not lying on `C`. -/
  vertSide : ∀ v : V, v ∉ C → Bool
  /-- Forward cycle darts lie on the Right (`true`) side and backward cycle darts lie on the
  Left (`false`) side. -/
  cycle_dart_sides : ∀ (i : ℕ) (hi : i < C.length)
      (hadj : G.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))),
    let d : G.Dart := ⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))), hadj⟩
    faceSide (faceOf M d) = true ∧ faceSide (faceOf M d.symm) = false
  /-- Non-cycle edges have the same side on both incident faces. -/
  noncycle_edge_same_side : ∀ d : G.Dart,
    (∀ (i : ℕ) (hi : i < C.length),
      d.edge ≠ s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) →
    faceSide (faceOf M d) = faceSide (faceOf M d.symm)
  /-- Every face incident to an off-cycle vertex `v ∉ C` lies on the same side as `v`. -/
  incident_face_eq_vertSide : ∀ {v : V} (hv : v ∉ C) {f : Face M},
    VertexIncidentFace M v f → faceSide f = vertSide v hv
  /-- Adjacent off-cycle vertices lie on the same side. -/
  adj_vertSide_eq : ∀ {u v : V} (hu : u ∉ C) (hv : v ∉ C),
    G.Adj u v → vertSide u hu = vertSide v hv

/-- **Jordan separation**: no walk in `G` avoiding `C` can connect a Left off-cycle vertex to a
Right off-cycle vertex. -/
theorem JordanPartition.not_reachable_of_ne_side {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {C : List V} (J : JordanPartition M C)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) (hne : J.vertSide u hu ≠ J.vertSide v hv) :
    ¬ (G.induce ({w : V | w ∈ C}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rintro ⟨p⟩
  have hconst : ∀ {a b : ({w : V | w ∈ C}ᶜ : Set V)},
      (G.induce ({w : V | w ∈ C}ᶜ : Set V)).Walk a b →
        J.vertSide a.1 a.2 = J.vertSide b.1 b.2 := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y z hxy _ ih => exact (J.adj_vertSide_eq x.2 y.2 hxy).trans ih
  exact hne (hconst p)

end JordanInterface

/-! ### 3. Proof of `exists_jordanPartition` via Cut Rotation System -/

section JordanCutConstruction

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Cutting a finite connected `PlanarMap G` along a simple cycle `C` yields a `JordanPartition`. -/
theorem exists_jordanPartition (hconn : G.Connected) (M : PlanarMap G)
    {C : List V} (hC : IsSimpleCycleList G C) :
    Nonempty (JordanPartition M C) := by
  classical
  rw [isSimpleCycleList_iff] at hC
  have _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  set k := C.length
  have hk3 : 3 ≤ k := hC.1
  have hk0 : 0 < k := by omega
  let v : Fin k → V := fun i ↦ C[i.1]'i.2
  have hv_inj : Function.Injective v := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  let dFwd : Fin k → G.Dart := fun i ↦ ⟨(v i, v (cNext hk0 i)), hC.2.2 i.1 i.2⟩
  let dBwd : Fin k → G.Dart := fun i ↦ (dFwd i).symm
  have hdFwd_inj : Function.Injective dFwd := fun i j h ↦
    hv_inj (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hdBwd_inj : Function.Injective dBwd := fun i j h ↦
    hdFwd_inj ((Function.LeftInverse.injective Dart.symm_symm) h)
  have hdFwd_ne_dBwd : ∀ i j : Fin k, dFwd i ≠ dBwd j := by
    intro i j h
    have h1 : v i = v (cNext hk0 j) := congrArg (fun d : G.Dart ↦ d.fst) h
    have h2 : v (cNext hk0 i) = v j := congrArg (fun d : G.Dart ↦ d.snd) h
    have hi : i = cNext hk0 j := hv_inj h1
    have hj : cNext hk0 i = j := hv_inj h2
    rw [hi] at hj
    exact cNext_cNext_ne_self hk3 j hj
  -- Cut dart space `X = G.Dart ⊕ (Fin k × Bool)`.
  let X := G.Dart ⊕ (Fin k × Bool)
  let fL : Fin k → X := fun i ↦ .inl (dFwd i)
  let bL : Fin k → X := fun i ↦ .inl (dBwd (cPrev hk0 i))
  let fR : Fin k → X := fun i ↦ .inr (i, false)
  let bR : Fin k → X := fun i ↦ .inr (cPrev hk0 i, true)
  -- Three involutions on `X`: `swF` swaps `dFwd i ↔ (i, false)`,
  -- `swB` swaps `dBwd j ↔ (j, true)`, `swR` swaps `(i, false) ↔ (cPrev i, true)`.
  let swFFun : X → X
    | .inl d => if h : ∃ i : Fin k, d = dFwd i then .inr (h.choose, false) else .inl d
    | .inr (i, false) => .inl (dFwd i)
    | .inr (i, true) => .inr (i, true)
  have hswF_inv : Function.Involutive swFFun := by
    rintro (d | ⟨i, false | true⟩)
    · dsimp only [swFFun]
      split_ifs with h
      · exact congrArg Sum.inl h.choose_spec.symm
      · simp [h]
    · dsimp only [swFFun]
      have hex : ∃ j : Fin k, dFwd i = dFwd j := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      have huniq : hex.choose = i := hdFwd_inj hex.choose_spec.symm
      rw [huniq]
    · rfl
  let swF : Equiv.Perm X := hswF_inv.toPerm swFFun
  let swBFun : X → X
    | .inl d => if h : ∃ j : Fin k, d = dBwd j then .inr (h.choose, true) else .inl d
    | .inr (j, true) => .inl (dBwd j)
    | .inr (j, false) => .inr (j, false)
  have hswB_inv : Function.Involutive swBFun := by
    rintro (d | ⟨j, false | true⟩)
    · dsimp only [swBFun]
      split_ifs with h
      · exact congrArg Sum.inl h.choose_spec.symm
      · simp [h]
    · rfl
    · dsimp only [swBFun]
      have hex : ∃ j' : Fin k, dBwd j = dBwd j' := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte]
      have huniq : hex.choose = j := hdBwd_inj hex.choose_spec.symm
      rw [huniq]
  let swB : Equiv.Perm X := hswB_inv.toPerm swBFun
  let swRFun : X → X
    | .inl d => .inl d
    | .inr (i, false) => .inr (cPrev hk0 i, true)
    | .inr (j, true) => .inr (cNext hk0 j, false)
  have hswR_inv : Function.Involutive swRFun := by
    rintro (d | ⟨i, false | true⟩)
    · rfl
    · simp [swRFun, cNext_cPrev]
    · simp [swRFun, cPrev_cNext]
  let swR : Equiv.Perm X := hswR_inv.toPerm swRFun
  -- Helpful simp lemmas for `swF, swB, swR`.
  have hswF_dFwd : ∀ i : Fin k, swF (.inl (dFwd i)) = .inr (i, false) := fun i ↦ by
    change swFFun (.inl (dFwd i)) = _
    dsimp only [swFFun]
    have hex : ∃ j : Fin k, dFwd i = dFwd j := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hdFwd_inj hex.choose_spec.symm]
  have hswF_of_ne : ∀ d : G.Dart, (∀ i : Fin k, d ≠ dFwd i) → swF (.inl d) = .inl d := fun d h ↦ by
    change swFFun (.inl d) = _; dsimp only [swFFun]
    have hnot : ¬ ∃ i : Fin k, d = dFwd i := fun ⟨i, hi⟩ ↦ h i hi
    simp [hnot]
  have hswF_inr_false : ∀ i : Fin k, swF (.inr (i, false)) = .inl (dFwd i) := fun _ ↦ rfl
  have hswF_inr_true : ∀ i : Fin k, swF (.inr (i, true)) = .inr (i, true) := fun _ ↦ rfl
  have hswB_dBwd : ∀ j : Fin k, swB (.inl (dBwd j)) = .inr (j, true) := fun j ↦ by
    change swBFun (.inl (dBwd j)) = _
    dsimp only [swBFun]
    have hex : ∃ j' : Fin k, dBwd j = dBwd j' := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hdBwd_inj hex.choose_spec.symm]
  have hswB_of_ne : ∀ d : G.Dart, (∀ j : Fin k, d ≠ dBwd j) → swB (.inl d) = .inl d := fun d h ↦ by
    change swBFun (.inl d) = _; dsimp only [swBFun]
    have hnot : ¬ ∃ j : Fin k, d = dBwd j := fun ⟨j, hj⟩ ↦ h j hj
    simp [hnot]
  have hswB_inr_true : ∀ j : Fin k, swB (.inr (j, true)) = .inl (dBwd j) := fun _ ↦ rfl
  have hswB_inr_false : ∀ j : Fin k, swB (.inr (j, false)) = .inr (j, false) := fun _ ↦ rfl
  -- Base permutations and cut permutations `ρCut`, `αCut`.
  let ρ₀ : Equiv.Perm X := M.rot.sumCongr 1
  let swapBool : Equiv.Perm (Fin k × Bool) :=
    Function.Involutive.toPerm (fun p : Fin k × Bool ↦ (p.1, !p.2))
      (fun ⟨_, b⟩ ↦ by cases b <;> rfl)
  let αCut : Equiv.Perm X := G.dartSymmPerm.sumCongr swapBool
  let ρCut : Equiv.Perm X := swF * swR * ρ₀ * swB
  -- Step 1: `vertOf` is invariant under `ρCut`.
  let vertOf : X → V
    | .inl d => d.fst
    | .inr (i, false) => v i
    | .inr (j, true) => v (cNext hk0 j)
  have hvert_swB : ∀ x : X, vertOf (swB x) = vertOf x := by
    rintro (d | ⟨j, false | true⟩)
    · by_cases h : ∃ j, d = dBwd j
      · rcases h with ⟨j, rfl⟩; rw [hswB_dBwd]; rfl
      · push Not at h; rw [hswB_of_ne d h]
    · rfl
    · rw [hswB_inr_true]; rfl
  have hvert_ρ₀ : ∀ x : X, vertOf (ρ₀ x) = vertOf x := by
    rintro (d | ⟨j, false | true⟩)
    · exact M.rot_fst d
    · rfl
    · rfl
  have hvert_swR : ∀ x : X, vertOf (swR x) = vertOf x := by
    rintro (d | ⟨i, false | true⟩)
    · rfl
    · change v (cNext hk0 (cPrev hk0 i)) = v i; rw [cNext_cPrev]
    · rfl
  have hvert_swF : ∀ x : X, vertOf (swF x) = vertOf x := by
    rintro (d | ⟨i, false | true⟩)
    · by_cases h : ∃ i, d = dFwd i
      · rcases h with ⟨i, rfl⟩; rw [hswF_dFwd]
      · push Not at h; rw [hswF_of_ne d h]
    · rfl
    · rfl
  have hvert_ρCut : ∀ x : X, vertOf (ρCut x) = vertOf x := fun x ↦ by
    simp only [ρCut, Equiv.Perm.mul_apply, hvert_swF, hvert_swR, hvert_ρ₀, hvert_swB]
  have hvert_ρCut_zpow : ∀ (z : ℤ) (x : X), vertOf ((ρCut ^ z) x) = vertOf x := by
    intro z
    refine Int.induction_on z (fun x ↦ by simp) ?_ ?_
    · intro n ih x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hvert_ρCut]
    · intro n ih x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have h1 := hvert_ρCut (ρCut⁻¹ x)
      simpa using h1.symm
  -- Step 2: Explicit action of `ρCut` on `bL i`, `fR i`, and `off-cycle` darts.
  have hρCut_bL : ∀ i : Fin k, ρCut (bL i) = fL i := fun i ↦ by
    simp only [ρCut, Equiv.Perm.mul_apply, bL, hswB_dBwd]
    change swF (swR (.inr (cPrev hk0 i, true))) = fL i
    change swF (.inr (cNext hk0 (cPrev hk0 i), false)) = fL i
    rw [cNext_cPrev, hswF_inr_false]
  have hρCut_fR : ∀ i : Fin k, ρCut (fR i) = bR i := fun i ↦ by
    simp only [ρCut, Equiv.Perm.mul_apply, fR, hswB_inr_false]
    change swF (swR (.inr (i, false))) = bR i
    change swF (.inr (cPrev hk0 i, true)) = bR i
    rfl
  have hρCut_bR : ∀ i : Fin k, ρCut (bR i) = swF (.inl (M.rot (dBwd (cPrev hk0 i)))) := fun i ↦ by
    simp only [ρCut, Equiv.Perm.mul_apply, bR, hswB_inr_true]
    rfl
  have hρCut_inl_of_ne : ∀ d : G.Dart, (∀ j : Fin k, d ≠ dBwd j) →
      ρCut (.inl d) = swF (.inl (M.rot d)) := fun d h ↦ by
    simp only [ρCut, Equiv.Perm.mul_apply, hswB_of_ne d h]; rfl
  -- Step 3: Exact orbit analysis of `ρCut` at every vertex `v i ∈ C`, giving `orbitCount ρCut`.
  have hcycle_at_vi : ∀ i : Fin k,
      (¬ ρCut.SameCycle (fL i) (fR i)) ∧
      (∀ x : X, vertOf x = v i → ρCut.SameCycle x (fL i) ∨ ρCut.SameCycle x (fR i)) := by
    intro i
    -- Let `m` be the period of `dFwd i` under `M.rot`, and `r < m` the first hit of `dBwd (cPrev
    -- i)`.
    have hsc_fb : M.rot.SameCycle (dFwd i) (dBwd (cPrev hk0 i)) :=
      M.sameCycle_of_fst_eq _ _ (by simp [dFwd, dBwd, cNext_cPrev])
    have hne_fb : dFwd i ≠ dBwd (cPrev hk0 i) := hdFwd_ne_dBwd i (cPrev hk0 i)
    let m : ℕ := Function.minimalPeriod M.rot (dFwd i)
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (M.rot.injective.mem_periodicPts _)
    have hm_pow : (M.rot ^ m) (dFwd i) = dFwd i := by
      rw [perm_pow_apply]; exact Function.iterate_minimalPeriod
    have hpow_inj : ∀ a b : ℕ, a < m → b < m →
        (M.rot ^ a) (dFwd i) = (M.rot ^ b) (dFwd i) → a = b := by
      intro a b ha hb heq
      by_contra hne
      wlog hab : a < b generalizing a b
      · exact this b a hb ha heq.symm (Ne.symm hne) (by omega)
      have hdiff : (M.rot ^ (b - a)) (dFwd i) = dFwd i := by
        have h1 : (M.rot ^ a) ((M.rot ^ (b - a)) (dFwd i)) = (M.rot ^ a) (dFwd i) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), heq]
        exact (M.rot ^ a).injective h1
      have hper : Function.IsPeriodicPt M.rot (b - a) (dFwd i) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, perm_pow_apply] using hdiff
      have hge := hper.minimalPeriod_le (by omega)
      omega
    obtain ⟨r0, hr0⟩ := hsc_fb.exists_nat_pow_eq
    let r : ℕ := r0 % m
    have hr_lt : r < m := Nat.mod_lt r0 hm_pos
    have hr_eq : (M.rot ^ r) (dFwd i) = dBwd (cPrev hk0 i) := by
      have h1 : (M.rot ^ r0) (dFwd i) = (M.rot ^ (r0 % m)) (dFwd i) := by
        rw [perm_pow_apply, perm_pow_apply]
        exact Function.iterate_mod_minimalPeriod_eq.symm
      rw [← h1, hr0]
    have hr_pos : 0 < r := by
      by_contra h0; have hr0' : r = 0 := by omega
      rw [hr0', pow_zero, Equiv.Perm.one_apply] at hr_eq
      exact hne_fb hr_eq
    have hrot_fst_pow : ∀ t : ℕ, ((M.rot ^ t) (dFwd i)).fst = v i := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
    -- Trace `ρCut ^ t` on `fL i` for `0 ≤ t ≤ r`:
    have hLeft_pow : ∀ t : ℕ, t ≤ r → (ρCut ^ t) (fL i) = .inl ((M.rot ^ t) (dFwd i)) := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hnb : ∀ j : Fin k, (M.rot ^ t) (dFwd i) ≠ dBwd j := by
          intro j hj
          have hj_eq : j = cPrev hk0 i := by
            have hf := congrArg (fun d : G.Dart ↦ d.fst) hj
            rw [hrot_fst_pow t] at hf
            have hnext : v i = v (cNext hk0 j) := hf
            rw [← cPrev_cNext hk0 j, ← hv_inj hnext]
          subst hj_eq
          have htr : t = r := hpow_inj t r (by omega) hr_lt (hj.trans hr_eq.symm)
          omega
        rw [hρCut_inl_of_ne _ hnb]
        have hstep : M.rot ((M.rot ^ t) (dFwd i)) = (M.rot ^ (t + 1)) (dFwd i) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep]
        have hnf : ∀ j : Fin k, (M.rot ^ (t + 1)) (dFwd i) ≠ dFwd j := by
          intro j hj
          have hj_eq : j = i := hv_inj (by
            have hf := congrArg (fun d : G.Dart ↦ d.fst) hj
            rw [hrot_fst_pow (t + 1)] at hf; exact hf.symm)
          subst hj_eq
          have ht0 : t + 1 = 0 := hpow_inj (t + 1) 0 (by omega) hm_pos (by simpa using hj)
          omega
        exact hswF_of_ne _ hnf
    have hLeft_close : (ρCut ^ (r + 1)) (fL i) = fL i := by
      rw [pow_succ', Equiv.Perm.mul_apply, hLeft_pow r le_rfl, hr_eq]
      exact hρCut_bL i
    -- Hence every `ρCut ^ t (fL i)` (`t : ℕ`) is `.inl _`, never `fR i = .inr _`!
    have hLeft_inl : ∀ t : ℕ, ∃ d : G.Dart, (ρCut ^ t) (fL i) = .inl d := by
      intro t
      have hmod : (ρCut ^ t) (fL i) = (ρCut ^ (t % (r + 1))) (fL i) := by
        have hdiv := Nat.div_add_mod t (r + 1)
        conv_lhs => rw [← hdiv, pow_add, Equiv.Perm.mul_apply]
        have hmul : ∀ q : ℕ, (ρCut ^ ((r + 1) * q)) (fL i) = fL i := by
          intro q; induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hLeft_close, ih]
        rw [pow_mul]
        clear hdiv hmul
        have hper : ∀ q : ℕ, ((ρCut ^ (r + 1)) ^ q) (fL i) = fL i := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hLeft_close]
        -- Use `pow_add` in reverse order:
        rw [← pow_mul]
        have hcomm : (ρCut ^ ((r + 1) * (t / (r + 1)))) * (ρCut ^ (t % (r + 1))) =
            (ρCut ^ (t % (r + 1))) * (ρCut ^ ((r + 1) * (t / (r + 1)))) := by
          rw [← pow_add, ← pow_add, Nat.add_comm]
        rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, pow_mul, hper]
      rw [hmod, hLeft_pow (t % (r + 1)) (Nat.lt_succ_iff.mp (Nat.mod_lt t (by omega)))]
      exact ⟨_, rfl⟩
    -- Trace `ρCut` on `fR i`: `fR i ↦ bR i ↦ .inl (M.rot^(r+1) (dFwd i)) ↦ ... ↦ .inl (M.rot^(m-1)
    -- (dFwd i)) ↦ fR i`.
    have hRight_pow : ∀ t : ℕ, r + 1 + t < m →
        (ρCut ^ (t + 2)) (fR i) = .inl ((M.rot ^ (r + 1 + t)) (dFwd i)) := by
      intro t; induction t with
      | zero =>
        intro ht
        rw [show 0 + 2 = 2 from rfl, pow_two, Equiv.Perm.mul_apply, hρCut_fR, hρCut_bR, ← hr_eq]
        have hstep : M.rot ((M.rot ^ r) (dFwd i)) = (M.rot ^ (r + 1)) (dFwd i) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep]
        have hnf : ∀ j : Fin k, (M.rot ^ (r + 1)) (dFwd i) ≠ dFwd j := by
          intro j hj
          have hj_eq : j = i := hv_inj (by
            have hf := congrArg (fun d : G.Dart ↦ d.fst) hj
            rw [hrot_fst_pow (r + 1)] at hf; exact hf.symm)
          subst hj_eq
          have := hpow_inj (r + 1) 0 (by omega) hm_pos (by simpa using hj)
          omega
        exact hswF_of_ne _ hnf
      | succ t ih =>
        intro ht
        rw [show t + 1 + 2 = (t + 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply,
          ih (by omega)]
        have hnb : ∀ j : Fin k, (M.rot ^ (r + 1 + t)) (dFwd i) ≠ dBwd j := by
          intro j hj
          have hj_eq : j = cPrev hk0 i := by
            have hf := congrArg (fun d : G.Dart ↦ d.fst) hj
            rw [hrot_fst_pow] at hf
            rw [← cPrev_cNext hk0 j, ← hv_inj hf]
          subst hj_eq
          have := hpow_inj (r + 1 + t) r (by omega) hr_lt (hj.trans hr_eq.symm)
          omega
        rw [hρCut_inl_of_ne _ hnb]
        have hstep : M.rot ((M.rot ^ (r + 1 + t)) (dFwd i)) =
            (M.rot ^ (r + 1 + (t + 1))) (dFwd i) := by
          rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
        rw [hstep]
        have hnf : ∀ j : Fin k, (M.rot ^ (r + 1 + (t + 1))) (dFwd i) ≠ dFwd j := by
          intro j hj
          have hj_eq : j = i := hv_inj (by
            have hf := congrArg (fun d : G.Dart ↦ d.fst) hj
            rw [hrot_fst_pow] at hf; exact hf.symm)
          subst hj_eq
          have := hpow_inj (r + 1 + (t + 1)) 0 ht hm_pos (by simpa using hj)
          omega
        exact hswF_of_ne _ hnf
    refine ⟨?_, ?_⟩
    · intro hsc
      obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
      obtain ⟨d, hd⟩ := hLeft_inl t
      rw [hd] at ht
      exact Sum.inl_ne_inr ht
    · intro x hx
      rcases x with d | ⟨j, false | true⟩
      · have hsc_d : M.rot.SameCycle (dFwd i) d := M.sameCycle_of_fst_eq _ _ hx.symm
        obtain ⟨s0, hs0⟩ := hsc_d.exists_nat_pow_eq
        let s : ℕ := s0 % m
        have hs_lt : s < m := Nat.mod_lt s0 hm_pos
        have hs_eq : (M.rot ^ s) (dFwd i) = d := by
          have h1 : (M.rot ^ s0) (dFwd i) = (M.rot ^ (s0 % m)) (dFwd i) := by
            rw [perm_pow_apply, perm_pow_apply]
            exact Function.iterate_mod_minimalPeriod_eq.symm
          rw [← h1, hs0]
        by_cases hsr : s ≤ r
        · left
          refine Equiv.Perm.SameCycle.symm ⟨(s : ℤ), ?_⟩
          rw [zpow_natCast, hLeft_pow s hsr, hs_eq]
        · right
          refine Equiv.Perm.SameCycle.symm ⟨((s - (r + 1) + 2 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, hRight_pow (s - (r + 1)) (by omega)]
          have hadd : r + 1 + (s - (r + 1)) = s := by omega
          rw [hadd, hs_eq]
      · have hj : j = i := hv_inj hx
        subst hj; right; exact .rfl
      · have hj : j = cPrev hk0 i := by
          have h1 : cNext hk0 j = i := hv_inj hx
          rw [← h1, cPrev_cNext]
        subst hj; right
        exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hρCut_fR i⟩
  -- Step 4: Count the three orbit numbers (`ρCut`, `αCut`, `ρCut * αCut`).
  have horb_αCut : TauCeti.orbitCount αCut = TauCeti.orbitCount G.dartSymmPerm + k := by
    rw [show αCut = G.dartSymmPerm.sumCongr swapBool from rfl, orbitCount_sumCongr]
    have hpm : TauCeti.IsPerfectMatching swapBool :=
      TauCeti.isPerfectMatching_iff.mpr
        ⟨fun ⟨_, b⟩ ↦ by cases b <;> rfl,
         fun ⟨_, b⟩ h ↦ by
           have hb := congrArg Prod.snd h
           cases b
           · exact Bool.false_ne_true (by change true = false at hb; exact hb.symm)
           · exact Bool.false_ne_true (by change false = true at hb; exact hb)⟩
    have h2 := hpm.two_mul_orbitCount
    have hcard : Nat.card (Fin k × Bool) = 2 * k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
    omega
  -- Face orbits of `ρCut * αCut`: explicit conjugacy to `M.facePerm ⊕ (cNextPerm ⊕ cNextPerm⁻¹)`.
  let φCut : Equiv.Perm X := ρCut * αCut
  have hφCut_fL : ∀ i : Fin k, φCut (fL i) = fL (cNext hk0 i) := fun i ↦ by
    simp only [φCut, ρCut, αCut, Equiv.Perm.mul_apply, fL]
    change swF (swR (ρ₀ (swB (.inl (dBwd i))))) = _
    rw [hswB_dBwd]
    change swF (swR (.inr (i, true))) = _
    change swF (.inr (cNext hk0 i, false)) = _
    rfl
  have hφCut_inr_true : ∀ j : Fin k, φCut (.inr (j, true)) = .inr (cPrev hk0 j, true) := fun j ↦ by
    simp only [φCut, ρCut, αCut, Equiv.Perm.mul_apply]
    change swF (swR (ρ₀ (swB (.inr (j, false))))) = _
    rw [hswB_inr_false]
    change swF (swR (.inr (j, false))) = _
    rfl
  have hφCut_swF : ∀ d : G.Dart, φCut (swF (.inl d)) = swF (.inl (M.facePerm d)) := by
    intro d
    by_cases h : ∃ i : Fin k, d = dFwd i
    · rcases h with ⟨i, rfl⟩
      rw [hswF_dFwd]
      simp only [φCut, ρCut, αCut, Equiv.Perm.mul_apply]
      change swF (swR (ρ₀ (swB (.inr (i, true))))) = _
      rw [hswB_inr_true]
      rfl
    · push Not at h
      rw [hswF_of_ne d h]
      simp only [φCut, ρCut, αCut, Equiv.Perm.mul_apply]
      have hnb : ∀ j : Fin k, d.symm ≠ dBwd j := fun j hj ↦
        h j (by have := congrArg Dart.symm hj; simpa [dBwd] using this)
      change swF (swR (ρ₀ (swB (.inl d.symm)))) = _
      rw [hswB_of_ne d.symm hnb]
      rfl
  let ψFace : G.Dart ⊕ (Fin k ⊕ Fin k) ≃ X :=
    { toFun := fun
        | .inl d => swF (.inl d)
        | .inr (.inl i) => fL i
        | .inr (.inr j) => .inr (j, true)
      invFun := fun
        | .inl d => if h : ∃ i : Fin k, d = dFwd i then .inr (.inl h.choose) else .inl d
        | .inr (i, false) => .inl (dFwd i)
        | .inr (j, true) => .inr (.inr j)
      left_inv := fun z ↦ by
        rcases z with d | (i | j)
        · by_cases h : ∃ i : Fin k, d = dFwd i
          · rcases h with ⟨i, rfl⟩; dsimp only; rw [hswF_dFwd]
          · push Not at h; dsimp only; rw [hswF_of_ne d h]
            have hnot : ¬ ∃ i : Fin k, d = dFwd i := fun ⟨i, hi⟩ ↦ h i hi
            simp [hnot]
        · dsimp only [fL]
          have hex : ∃ j : Fin k, dFwd i = dFwd j := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [hdFwd_inj hex.choose_spec.symm]
        · rfl
      right_inv := fun x ↦ by
        rcases x with d | ⟨i, false | true⟩
        · by_cases h : ∃ i : Fin k, d = dFwd i
          · rcases h with ⟨i, rfl⟩
            have hex : ∃ j : Fin k, dFwd i = dFwd j := ⟨i, rfl⟩
            simp only [hex, ↓reduceDIte]
            rw [hdFwd_inj hex.choose_spec.symm]
          · push Not at h
            have hnot : ¬ ∃ i : Fin k, d = dFwd i := fun ⟨i, hi⟩ ↦ h i hi
            simp only [hnot, ↓reduceDIte]
            exact hswF_of_ne d h
        · exact hswF_dFwd i
        · rfl }
  have hψFace_conj :
      ψFace.permCongr (M.facePerm.sumCongr ((cNextPerm hk0).sumCongr (cNextPerm hk0)⁻¹)) =
        φCut := by
    apply Equiv.ext; intro x
    rw [Equiv.permCongr_apply]
    obtain ⟨z, rfl⟩ := ψFace.surjective x
    rw [ψFace.symm_apply_apply]
    rcases z with d | (i | j)
    · exact (hφCut_swF d).symm
    · exact (hφCut_fL i).symm
    · exact (hφCut_inr_true j).symm
  have horb_φCut : TauCeti.orbitCount φCut = TauCeti.orbitCount M.facePerm + 2 := by
    rw [← hψFace_conj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, orbitCount_sumCongr,
      orbitCount_cNextPerm hk0, orbitCount_cNextPerm_inv hk0]
  -- Vertex orbits of `ρCut`: explicit bijection `Quotient ρCut.SameCycle ≃ Quotient M.rot.SameCycle
  -- ⊕ Fin k`.
  have horb_ρCut : TauCeti.orbitCount ρCut = TauCeti.orbitCount M.rot + k := by
    rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
    have hnoiso : ∀ w : V, ∃ w' : V, G.Adj w w' := fun w ↦ by
      by_cases hw : w = v ⟨0, hk0⟩
      · subst hw; exact ⟨v (cNext hk0 ⟨0, hk0⟩), hC.2.2 0 hk0⟩
      · obtain ⟨p⟩ := hconn.preconnected w (v ⟨0, hk0⟩)
        cases p with
        | nil => exact (hw rfl).elim
        | cons hadj _ => exact ⟨_, hadj⟩
    have hrot_orb_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
        (⟦d₁⟧ : Quotient (Equiv.Perm.SameCycle.setoid M.rot)) = ⟦d₂⟧ :=
      fun d₁ d₂ h ↦ Quotient.sound (M.sameCycle_of_fst_eq d₁ d₂ h)
    let toQ : X → Quotient (Equiv.Perm.SameCycle.setoid M.rot) ⊕ Fin k := fun x ↦
      if h : ∃ i : Fin k, ρCut.SameCycle x (fR i) then .inr h.choose
      else .inl ⟦⟨(vertOf x, (hnoiso (vertOf x)).choose), (hnoiso (vertOf x)).choose_spec⟩⟧
    have htoQ_inv : ∀ x y : X, ρCut.SameCycle x y → toQ x = toQ y := by
      intro x y hxy
      have hv_eq : vertOf x = vertOf y := by
        rcases hxy with ⟨z, rfl⟩; exact (hvert_ρCut_zpow z x).symm
      dsimp only [toQ]
      by_cases hx : ∃ i : Fin k, ρCut.SameCycle x (fR i)
      · have hy : ∃ i : Fin k, ρCut.SameCycle y (fR i) :=
          let ⟨i, hi⟩ := hx; ⟨i, hxy.symm.trans hi⟩
        simp only [hx, hy, ↓reduceDIte]
        congr 1
        have hsc : ρCut.SameCycle (fR hx.choose) (fR hy.choose) :=
          hx.choose_spec.symm.trans (hxy.trans hy.choose_spec)
        rcases hsc with ⟨z, hz⟩
        have hvf : vertOf (fR hx.choose) = vertOf (fR hy.choose) := by
          rw [← hz, hvert_ρCut_zpow]
        exact hv_inj hvf
      · have hy : ¬ ∃ i : Fin k, ρCut.SameCycle y (fR i) :=
          fun ⟨i, hi⟩ ↦ hx ⟨i, hxy.trans hi⟩
        simp only [hx, hy, ↓reduceDIte]
        congr 1
        exact hrot_orb_eq _ _ hv_eq
    let fromQ : Quotient (Equiv.Perm.SameCycle.setoid M.rot) ⊕ Fin k →
        Quotient (Equiv.Perm.SameCycle.setoid ρCut)
      | .inl q => Quotient.liftOn q
          (fun d ↦ if h : ∃ i : Fin k, d.fst = v i then ⟦fL h.choose⟧ else ⟦.inl d⟧)
          (fun d₁ d₂ hsc ↦ by
            have hfst : d₁.fst = d₂.fst := by
              rcases hsc with ⟨z, rfl⟩
              have hrot_zpow : ∀ (w : ℤ) (d : G.Dart), ((M.rot ^ w) d).fst = d.fst := by
                intro w
                induction w using Int.induction_on with
                | zero => intro d; simp
                | succ n ih => intro d; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, M.rot_fst]
                | pred n ih =>
                  intro d
                  rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
                  have h1 := M.rot_fst (M.rot⁻¹ d)
                  simpa using h1.symm
              exact (hrot_zpow z d₁).symm
            by_cases h1 : ∃ i : Fin k, d₁.fst = v i
            · have h2 : ∃ i : Fin k, d₂.fst = v i := hfst ▸ h1
              simp only [h1, h2, ↓reduceDIte]
              have hch : h1.choose = h2.choose :=
                hv_inj (h1.choose_spec.symm.trans (hfst.trans h2.choose_spec))
              rw [hch]
            · have h2 : ¬ ∃ i : Fin k, d₂.fst = v i := fun h ↦ h1 (hfst ▸ h)
              simp only [h1, h2, ↓reduceDIte]
              apply Quotient.sound
              obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
              refine ⟨(t : ℤ), ?_⟩
              rw [zpow_natCast]
              have hpow_off : ∀ n : ℕ, (ρCut ^ n) (.inl d₁) = .inl ((M.rot ^ n) d₁) := by
                intro n; induction n with
                | zero => rfl
                | succ n ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih]
                  have hfst_n : ((M.rot ^ n) d₁).fst = d₁.fst := by
                    clear ih ht; induction n with
                    | zero => rfl
                    | succ n ih' => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih']
                  have hnb : ∀ j : Fin k, (M.rot ^ n) d₁ ≠ dBwd j := fun j hj ↦
                    h1 ⟨cNext hk0 j, hfst_n.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)⟩
                  rw [hρCut_inl_of_ne _ hnb]
                  have hstep : M.rot ((M.rot ^ n) d₁) = (M.rot ^ (n + 1)) d₁ := by
                    rw [pow_succ', Equiv.Perm.mul_apply]
                  rw [hstep]
                  have hnf : ∀ j : Fin k, (M.rot ^ (n + 1)) d₁ ≠ dFwd j := fun j hj ↦
                    h1 ⟨j, by
                      have hfn : ((M.rot ^ (n + 1)) d₁).fst = d₁.fst := by
                        rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, hfst_n]
                      exact hfn.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)⟩
                  exact hswF_of_ne _ hnf
              rw [hpow_off t, ht])
      | .inr i => ⟦fR i⟧
    let eqQ : Quotient (Equiv.Perm.SameCycle.setoid ρCut) ≃
        Quotient (Equiv.Perm.SameCycle.setoid M.rot) ⊕ Fin k :=
      { toFun := Quotient.lift toQ htoQ_inv
        invFun := fromQ
        left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
          dsimp only [Quotient.lift_mk, toQ]
          by_cases hx : ∃ i : Fin k, ρCut.SameCycle x (fR i)
          · simp only [hx, ↓reduceDIte, fromQ]
            exact Quotient.sound hx.choose_spec.symm
          · simp only [hx, ↓reduceDIte, fromQ, Quotient.liftOn_mk]
            by_cases hvx : ∃ i : Fin k, vertOf x = v i
            · simp only [hvx, ↓reduceDIte]
              rcases (hcycle_at_vi hvx.choose).2 x hvx.choose_spec with hL | hR
              · exact Quotient.sound hL.symm
              · exact (hx ⟨hvx.choose, hR⟩).elim
            · simp only [hvx, ↓reduceDIte]
              rcases x with d | ⟨i, false | true⟩
              · apply Quotient.sound
                let d₀ : G.Dart := ⟨(d.fst, (hnoiso d.fst).choose), (hnoiso d.fst).choose_spec⟩
                have hsc : M.rot.SameCycle d₀ d := M.sameCycle_of_fst_eq _ _ rfl
                obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
                refine ⟨(t : ℤ), ?_⟩
                rw [zpow_natCast]
                have hpow_off : ∀ n : ℕ, (ρCut ^ n) (.inl d₀) = .inl ((M.rot ^ n) d₀) := by
                  intro n; induction n with
                  | zero => rfl
                  | succ n ih =>
                    rw [pow_succ', Equiv.Perm.mul_apply, ih]
                    have hfst_n : ((M.rot ^ n) d₀).fst = d.fst := by
                      clear ih ht; induction n with
                      | zero => rfl
                      | succ n ih' => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih']
                    have hnb : ∀ j : Fin k, (M.rot ^ n) d₀ ≠ dBwd j := fun j hj ↦
                      hvx ⟨cNext hk0 j, hfst_n.symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hj)⟩
                    rw [hρCut_inl_of_ne _ hnb]
                    have hstep : M.rot ((M.rot ^ n) d₀) = (M.rot ^ (n + 1)) d₀ := by
                      rw [pow_succ', Equiv.Perm.mul_apply]
                    rw [hstep]
                    have hnf : ∀ j : Fin k, (M.rot ^ (n + 1)) d₀ ≠ dFwd j := fun j hj ↦
                      hvx ⟨j, by
                        have hfn : ((M.rot ^ (n + 1)) d₀).fst = d.fst := by
                          rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, hfst_n]
                        exact hfn.symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hj)⟩
                    exact hswF_of_ne _ hnf
                rw [hpow_off t, ht]
              · exact (hvx ⟨i, rfl⟩).elim
              · exact (hvx ⟨cNext hk0 i, rfl⟩).elim
        right_inv := fun y ↦ by
          rcases y with q | i
          · induction q using Quotient.inductionOn with | _ d =>
            dsimp only [fromQ, Quotient.liftOn_mk]
            by_cases h : ∃ i : Fin k, d.fst = v i
            · simp only [h, ↓reduceDIte, Quotient.lift_mk, toQ]
              have hnot : ¬ ∃ j : Fin k, ρCut.SameCycle (fL h.choose) (fR j) := by
                rintro ⟨j, hj⟩
                have hv_eq : v h.choose = v j := by
                  rcases hj with ⟨z, hz⟩
                  simpa [vertOf, fL, fR] using (hvert_ρCut_zpow z (fL h.choose)).symm.trans
                    (congrArg vertOf hz)
                have hji : h.choose = j := hv_inj hv_eq
                subst hji
                exact (hcycle_at_vi h.choose).1 hj
              simp only [hnot, ↓reduceDIte]
              congr 1; exact hrot_orb_eq _ _ h.choose_spec.symm
            · simp only [h, ↓reduceDIte, Quotient.lift_mk, toQ]
              have hnot : ¬ ∃ j : Fin k, ρCut.SameCycle (.inl d) (fR j) := by
                rintro ⟨j, hj⟩
                rcases hj with ⟨z, hz⟩
                exact h ⟨j, (hvert_ρCut_zpow z (.inl d)).symm.trans (congrArg vertOf hz)⟩
              simp only [hnot, ↓reduceDIte]
              congr 1; exact hrot_orb_eq _ _ rfl
          · dsimp only [fromQ, Quotient.lift_mk, toQ]
            have hex : ∃ j : Fin k, ρCut.SameCycle (fR i) (fR j) := ⟨i, .rfl⟩
            simp only [hex, ↓reduceDIte]
            congr 1
            rcases hex.choose_spec with ⟨z, hz⟩
            exact hv_inj ((hvert_ρCut_zpow z (fR i)).symm.trans (congrArg vertOf hz)).symm }
    rw [Nat.card_congr eqQ, Nat.card_sum, Nat.card_fin]
  -- Step 5: Compute `dartEulerChar ρCut αCut = 4`, so `⟨ρCut, αCut⟩` has `≥ 2` orbits!
  let H : Subgroup (Equiv.Perm X) := Subgroup.closure {ρCut, αCut}
  have hρ_mem : ρCut ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα_mem : αCut ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hφ_mem : φCut ∈ H := H.mul_mem hρ_mem hα_mem
  have heuler_cut : TauCeti.dartEulerChar ρCut αCut = 4 := by
    have hcardX : Fintype.card X = Nat.card G.Dart + 2 * k := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Nat.card_eq_fintype_card]; omega
    have hM := M.euler_eq_two
    have hM_face : TauCeti.orbitCount (G.dartSymmPerm * M.rot) = TauCeti.orbitCount M.facePerm := by
      have hconj : G.dartSymmPerm.permCongr M.facePerm = G.dartSymmPerm * M.rot := by
        apply Equiv.ext; intro d
        change (M.rot d.symm.symm).symm = (M.rot d).symm; simp
      rw [← hconj, Equiv.orbitCount_permCongr]
    rw [dartEulerChar_eq_sum_sub_card_mul_right, horb_ρCut, horb_αCut, horb_φCut, hcardX]
    omega
  have horbits_ge_two : 2 ≤ Nat.card (MulAction.orbitRel.Quotient H X) := by
    have hle := TauCeti.dartEulerChar_le_two_mul_orbits ρCut αCut
    rw [heuler_cut] at hle
    change (4 : ℤ) ≤ 2 * (Nat.card (MulAction.orbitRel.Quotient H X) : ℤ) at hle
    have hle' : (2 : ℤ) ≤ Nat.card (MulAction.orbitRel.Quotient H X) := by omega
    exact_mod_cast hle'
  -- Step 6: Every `x : X` is in the `H`-orbit of either `fL 0` or `fR 0`!
  have hrel_ρ : ∀ x : X, MulAction.orbitRel H X x (ρCut x) := fun x ↦
    ⟨⟨ρCut⁻¹, H.inv_mem hρ_mem⟩, by change ρCut⁻¹ (ρCut x) = x; simp⟩
  have hrel_α : ∀ x : X, MulAction.orbitRel H X x (αCut x) := fun x ↦
    ⟨⟨αCut⁻¹, H.inv_mem hα_mem⟩, by change αCut⁻¹ (αCut x) = x; simp⟩
  have hrel_ρ_sc : ∀ {x y : X}, ρCut.SameCycle x y → MulAction.orbitRel H X x y := by
    intro x y ⟨z, hz⟩
    exact ⟨⟨ρCut ^ (-z), H.zpow_mem hρ_mem (-z)⟩, by
      change (ρCut ^ (-z)) y = x; rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
  have hrel_φ_sc : ∀ {x y : X}, φCut.SameCycle x y → MulAction.orbitRel H X x y := by
    intro x y ⟨z, hz⟩
    exact ⟨⟨φCut ^ (-z), H.zpow_mem hφ_mem (-z)⟩, by
      change (φCut ^ (-z)) y = x; rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
  have hL_all' : ∀ i : Fin k, MulAction.orbitRel H X (fL i) (fL ⟨0, hk0⟩) := by
    intro i
    obtain ⟨n, hn⟩ := (cNextPerm_sameCycle hk0 i ⟨0, hk0⟩).exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (φCut ^ m) (fL i) = fL (((cNextPerm hk0) ^ m) i) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : (φCut ^ (m + 1)) (fL i) = φCut ((φCut ^ m) (fL i)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have h2 : ((cNextPerm hk0) ^ (m + 1)) i = cNext hk0 (((cNextPerm hk0) ^ m) i) := by
          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [h1, ih, hφCut_fL, h2]
    exact hrel_φ_sc ⟨(n : ℤ), by rw [zpow_natCast, hpow n, hn]⟩
  have hR_all : ∀ i : Fin k, MulAction.orbitRel H X (fR i) (fR ⟨0, hk0⟩) := by
    intro i
    have hstep : ∀ j : Fin k, MulAction.orbitRel H X (.inr (j, true)) (.inr (⟨0, hk0⟩, true)) := by
      intro j
      obtain ⟨n, hn⟩ := (cNextPerm_sameCycle hk0 ⟨0, hk0⟩ j).exists_nat_pow_eq
      have hpow : ∀ m : ℕ, (φCut ^ m) (.inr (j, true)) =
          .inr ((((cNextPerm hk0)⁻¹) ^ m) j, true) := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          have h1 : (φCut ^ (m + 1)) (.inr (j, true)) = φCut ((φCut ^ m) (.inr (j, true))) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : (((cNextPerm hk0)⁻¹) ^ (m + 1)) j =
              cPrev hk0 ((((cNextPerm hk0)⁻¹) ^ m) j) := by
            rw [pow_succ', Equiv.Perm.mul_apply]; rfl
          rw [h1, ih, hφCut_inr_true, h2]
      have hinv : (((cNextPerm hk0)⁻¹) ^ n) j = ⟨0, hk0⟩ := by
        rw [← hn, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact hrel_φ_sc ⟨(n : ℤ), by rw [zpow_natCast, hpow n, hinv]⟩
    have h1 : MulAction.orbitRel H X (fR i) (bR i) := by
      rw [← hρCut_fR i]; exact hrel_ρ (fR i)
    have h2 : MulAction.orbitRel H X (fR ⟨0, hk0⟩) (bR ⟨0, hk0⟩) := by
      rw [← hρCut_fR ⟨0, hk0⟩]; exact hrel_ρ (fR ⟨0, hk0⟩)
    exact (MulAction.orbitRel H X).trans h1
      ((MulAction.orbitRel H X).trans (hstep (cPrev hk0 i))
        ((MulAction.orbitRel H X).trans ((MulAction.orbitRel H X).symm (hstep (cPrev hk0 ⟨0, hk0⟩)))
          ((MulAction.orbitRel H X).symm h2)))
  have hcover : ∀ x : X,
      MulAction.orbitRel H X x (fL ⟨0, hk0⟩) ∨ MulAction.orbitRel H X x (fR ⟨0, hk0⟩) := by
    -- First show every `x` with `vertOf x = v i` reaches `fL 0` or `fR 0`.
    have hon : ∀ (x : X) (i : Fin k), vertOf x = v i →
        MulAction.orbitRel H X x (fL ⟨0, hk0⟩) ∨ MulAction.orbitRel H X x (fR ⟨0, hk0⟩) := by
      intro x i hxi
      rcases (hcycle_at_vi i).2 x hxi with hL | hR
      · exact Or.inl ((MulAction.orbitRel H X).trans (hrel_ρ_sc hL) (hL_all' i))
      · exact Or.inr ((MulAction.orbitRel H X).trans (hrel_ρ_sc hR) (hR_all i))
    -- Walk in `G` from `vertOf x` to `v 0`!
    have hwalk : ∀ {a b : V} (p : G.Walk a b) (x : X), vertOf x = a →
        (∃ i : Fin k, b = v i) →
        MulAction.orbitRel H X x (fL ⟨0, hk0⟩) ∨ MulAction.orbitRel H X x (fR ⟨0, hk0⟩) := by
      intro a b p
      induction p with
      | nil =>
        intro x hxa ⟨i, hi⟩; exact hon x i (hxa.trans hi)
      | @cons a b c hab q ih =>
        intro x hxa hbi
        by_cases ha : ∃ i : Fin k, a = v i
        · rcases ha with ⟨i, hi⟩; exact hon x i (hxa.trans hi)
        · -- `a ∉ C`: `x` is `.inl d` with `d.fst = a`, and `M.rot` connects `d` to `⟨(a, b), hab⟩`!
          let dab : G.Dart := ⟨(a, b), hab⟩
          have hsc_x : ρCut.SameCycle x (.inl dab) := by
            rcases x with d | ⟨j, false | true⟩
            · have hscM : M.rot.SameCycle d dab := M.sameCycle_of_fst_eq d dab hxa
              obtain ⟨t, ht⟩ := hscM.exists_nat_pow_eq
              refine ⟨(t : ℤ), ?_⟩
              rw [zpow_natCast]
              have hpow_off : ∀ n : ℕ, (ρCut ^ n) (.inl d) = .inl ((M.rot ^ n) d) := by
                intro n; induction n with
                | zero => rfl
                | succ n ih' =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih']
                  have hfst_n : ((M.rot ^ n) d).fst = a := by
                    clear ih' ht; induction n with
                    | zero => exact hxa
                    | succ n ih'' => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih'']
                  have hnb : ∀ j : Fin k, (M.rot ^ n) d ≠ dBwd j := fun j hj ↦
                    ha ⟨cNext hk0 j, hfst_n.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)⟩
                  rw [hρCut_inl_of_ne _ hnb]
                  have hstep : M.rot ((M.rot ^ n) d) = (M.rot ^ (n + 1)) d := by
                    rw [pow_succ', Equiv.Perm.mul_apply]
                  rw [hstep]
                  have hnf : ∀ j : Fin k, (M.rot ^ (n + 1)) d ≠ dFwd j := fun j hj ↦
                    ha ⟨j, by
                      have hfn : ((M.rot ^ (n + 1)) d).fst = a := by
                        rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, hfst_n]
                      exact hfn.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)⟩
                  exact hswF_of_ne _ hnf
              rw [hpow_off t, ht]
            · exact (ha ⟨j, hxa.symm⟩).elim
            · exact (ha ⟨cNext hk0 j, hxa.symm⟩).elim
          have hstep_α : MulAction.orbitRel H X (.inl dab) (.inl dab.symm) := hrel_α (.inl dab)
          have hstep : MulAction.orbitRel H X x (.inl dab.symm) :=
            (MulAction.orbitRel H X).trans (hrel_ρ_sc hsc_x) hstep_α
          rcases ih (.inl dab.symm) rfl hbi with hL | hR
          · exact Or.inl ((MulAction.orbitRel H X).trans hstep hL)
          · exact Or.inr ((MulAction.orbitRel H X).trans hstep hR)
    intro x
    obtain ⟨p⟩ := hconn.preconnected (vertOf x) (v ⟨0, hk0⟩)
    exact hwalk p x rfl ⟨⟨0, hk0⟩, rfl⟩
  -- Step 7: Therefore `fL 0` and `fR 0` are NOT in the same `H`-orbit!
  have hLR_disj : ¬ MulAction.orbitRel H X (fL ⟨0, hk0⟩) (fR ⟨0, hk0⟩) := by
    intro hsame
    have hsub : Subsingleton (MulAction.orbitRel.Quotient H X) := by
      refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound ?_⟩
      have hx : MulAction.orbitRel H X x (fL ⟨0, hk0⟩) := by
        rcases hcover x with hL | hR
        · exact hL
        · exact (MulAction.orbitRel H X).trans hR ((MulAction.orbitRel H X).symm hsame)
      have hy : MulAction.orbitRel H X y (fL ⟨0, hk0⟩) := by
        rcases hcover y with hL | hR
        · exact hL
        · exact (MulAction.orbitRel H X).trans hR ((MulAction.orbitRel H X).symm hsame)
      exact (MulAction.orbitRel H X).trans hx ((MulAction.orbitRel H X).symm hy)
    have hne : Nonempty (MulAction.orbitRel.Quotient H X) := ⟨⟦fL ⟨0, hk0⟩⟧⟩
    have hcard1 : Nat.card (MulAction.orbitRel.Quotient H X) = 1 := Nat.card_unique
    omega
  -- Step 8: Define `xSide x : Bool := decide (MulAction.orbitRel H X x (fR 0))` and verify all
  -- axioms!
  let xSide : X → Bool := fun x ↦ decide (MulAction.orbitRel H X x (fR ⟨0, hk0⟩))
  have hxSide_eq_of_rel : ∀ {x y : X}, MulAction.orbitRel H X x y → xSide x = xSide y := by
    intro x y hxy
    simp only [xSide, decide_eq_decide]
    exact ⟨fun hx ↦ (MulAction.orbitRel H X).trans ((MulAction.orbitRel H X).symm hxy) hx,
           fun hy ↦ (MulAction.orbitRel H X).trans hxy hy⟩
  have hxSide_fL : ∀ i : Fin k, xSide (fL i) = false := fun i ↦ by
    simp only [xSide, decide_eq_false_iff_not]
    intro hR
    exact hLR_disj ((MulAction.orbitRel H X).trans ((MulAction.orbitRel H X).symm (hL_all' i)) hR)
  have hxSide_fR : ∀ i : Fin k, xSide (fR i) = true := fun i ↦ by
    simp only [xSide, decide_eq_true_eq]
    exact hR_all i
  have hdart_face_const : ∀ d₁ d₂ : G.Dart, M.SameFace d₁ d₂ →
      xSide (swF (.inl d₁)) = xSide (swF (.inl d₂)) := by
    intro d₁ d₂ hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (φCut ^ m) (swF (.inl d₁)) = swF (.inl ((M.facePerm ^ m) d₁)) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : (φCut ^ (m + 1)) (swF (.inl d₁)) = φCut ((φCut ^ m) (swF (.inl d₁))) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have h2 : (M.facePerm ^ (m + 1)) d₁ = M.facePerm ((M.facePerm ^ m) d₁) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, ih, hφCut_swF, h2]
    exact hxSide_eq_of_rel (hrel_φ_sc ⟨(n : ℤ), by rw [zpow_natCast, hpow n, hn]⟩)
  let faceSide : Face M → Bool := Quotient.lift (fun d ↦ xSide (swF (.inl d))) hdart_face_const
  have hnoiso : ∀ w : V, ∃ w' : V, G.Adj w w' := fun w ↦ by
    by_cases hw : w = v ⟨0, hk0⟩
    · subst hw; exact ⟨v (cNext hk0 ⟨0, hk0⟩), hC.2.2 0 hk0⟩
    · obtain ⟨p⟩ := hconn.preconnected w (v ⟨0, hk0⟩)
      cases p with
      | nil => exact (hw rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
  let vertSide : ∀ w : V, w ∉ C → Bool := fun w _ ↦
    xSide (.inl ⟨(w, (hnoiso w).choose), (hnoiso w).choose_spec⟩)
  have hoff_same_vert : ∀ {d₁ d₂ : G.Dart}, d₁.fst ∉ C → d₁.fst = d₂.fst →
      xSide (.inl d₁) = xSide (.inl d₂) := by
    intro d₁ d₂ hnot hfst
    have hscM : M.rot.SameCycle d₁ d₂ := M.sameCycle_of_fst_eq d₁ d₂ hfst
    obtain ⟨t, ht⟩ := hscM.exists_nat_pow_eq
    have hpow_off : ∀ n : ℕ, (ρCut ^ n) (.inl d₁) = .inl ((M.rot ^ n) d₁) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hfst_n : ((M.rot ^ n) d₁).fst = d₁.fst := by
          clear ih ht; induction n with
          | zero => rfl
          | succ n ih' => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih']
        have hnb : ∀ j : Fin k, (M.rot ^ n) d₁ ≠ dBwd j := fun j hj ↦
          hnot (by
            have h1 : d₁.fst = v (cNext hk0 j) :=
              hfst_n.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)
            rw [h1]; exact List.getElem_mem _)
        rw [hρCut_inl_of_ne _ hnb]
        have hstep : M.rot ((M.rot ^ n) d₁) = (M.rot ^ (n + 1)) d₁ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep]
        have hnf : ∀ j : Fin k, (M.rot ^ (n + 1)) d₁ ≠ dFwd j := fun j hj ↦
          hnot (by
            have hfn : ((M.rot ^ (n + 1)) d₁).fst = d₁.fst := by
              rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, hfst_n]
            have h1 : d₁.fst = v j :=
              hfn.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hj)
            rw [h1]; exact List.getElem_mem _)
        exact hswF_of_ne _ hnf
    exact hxSide_eq_of_rel (hrel_ρ_sc ⟨(t : ℤ), by rw [zpow_natCast, hpow_off t, ht]⟩)
  refine ⟨{
    faceSide := faceSide
    vertSide := vertSide
    cycle_dart_sides := by
      intro i hi hadj
      let fi : Fin k := ⟨i, hi⟩
      have hd_eq : (⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))), hadj⟩ :
          G.Dart) = dFwd fi := rfl
      constructor
      · change xSide (swF (.inl (dFwd fi))) = true
        rw [hswF_dFwd, hxSide_fR]
      · change xSide (swF (.inl (dBwd fi))) = false
        rw [hswF_of_ne (dBwd fi) (fun j h ↦ hdFwd_ne_dBwd j fi h.symm)]
        have hrel1 : MulAction.orbitRel H X (.inl (dBwd fi)) (fL (cNext hk0 fi)) := by
          have hb : (.inl (dBwd fi) : X) = bL (cNext hk0 fi) := by
            simp [bL, cPrev_cNext]
          rw [hb, ← hρCut_bL (cNext hk0 fi)]
          exact hrel_ρ (bL (cNext hk0 fi))
        rw [hxSide_eq_of_rel hrel1, hxSide_fL]
    noncycle_edge_same_side := by
      intro d hne
      have hnf : ∀ i : Fin k, d ≠ dFwd i := fun i hi ↦
        hne i.1 i.2 (by rw [hi]; rfl)
      have hnf' : ∀ i : Fin k, d.symm ≠ dFwd i := fun i hi ↦
        hne i.1 i.2 (by rw [← Dart.edge_symm, hi]; rfl)
      change xSide (swF (.inl d)) = xSide (swF (.inl d.symm))
      rw [hswF_of_ne d hnf, hswF_of_ne d.symm hnf']
      exact hxSide_eq_of_rel (hrel_α (.inl d))
    incident_face_eq_vertSide := by
      intro w hw f hinc
      rw [vertexIncidentFace_iff] at hinc
      rcases hinc with ⟨d, rfl, hfst⟩
      change xSide (swF (.inl d)) = vertSide w hw
      have hnf : ∀ i : Fin k, d ≠ dFwd i := fun i hi ↦
        hw (by rw [← hfst, hi]; exact List.getElem_mem _)
      rw [hswF_of_ne d hnf]
      exact hoff_same_vert (hfst ▸ hw) hfst
    adj_vertSide_eq := by
      intro u w hu hw hadj
      let d : G.Dart := ⟨(u, w), hadj⟩
      have h1 : vertSide u hu = xSide (.inl d) := hoff_same_vert hu rfl
      have h2 : vertSide w hw = xSide (.inl d.symm) := hoff_same_vert hw rfl
      rw [h1, h2]
      exact hxSide_eq_of_rel (hrel_α (.inl d))
  }⟩

end JordanCutConstruction

/-! ### 4. `ZMod 2` Dual-Coboundary Uniqueness on Connected Planar Maps -/

section DualHomology

/-- If two `ZMod 2`-valued face colorings `χ₁, χ₂ : Face M → ZMod 2` have the same jump across
every edge of a connected `PlanarMap G`, then `χ₁ - χ₂` is constant on `Face M`. -/
theorem faceColor_sub_const_of_same_jump {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (M : PlanarMap G) (χ₁ χ₂ : Face M → ZMod 2)
    (hsame : ∀ d : G.Dart,
      χ₁ (faceOf M d) - χ₁ (faceOf M d.symm) = χ₂ (faceOf M d) - χ₂ (faceOf M d.symm)) :
    ∀ f₁ f₂ : Face M, χ₁ f₁ - χ₂ f₁ = χ₁ f₂ - χ₂ f₂ := by
  let δ : Face M → ZMod 2 := fun f ↦ χ₁ f - χ₂ f
  have hsymm : ∀ d : G.Dart, δ (faceOf M d) = δ (faceOf M d.symm) := by
    intro d
    have h := hsame d
    dsimp only [δ]
    calc χ₁ (faceOf M d) - χ₂ (faceOf M d)
        = (χ₁ (faceOf M d) - χ₁ (faceOf M d.symm)) - (χ₂ (faceOf M d) - χ₂ (faceOf M d.symm)) +
          (χ₁ (faceOf M d.symm) - χ₂ (faceOf M d.symm)) := by ring
      _ = χ₁ (faceOf M d.symm) - χ₂ (faceOf M d.symm) := by rw [h, sub_self, zero_add]
  have hrot : ∀ d : G.Dart, δ (faceOf M d) = δ (faceOf M (M.rot d)) := by
    intro d
    rw [hsymm d]
    have hstep : M.facePerm d.symm = M.rot d := by
      rw [M.facePerm_apply, Dart.symm_symm]
    rw [← hstep, faceOf_facePerm]
  have hfst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → δ (faceOf M d₁) = δ (faceOf M d₂) := by
    intro d₁ d₂ h
    have _ : Finite G.Dart := M.finite_dart
    obtain ⟨n, rfl⟩ := (M.sameCycle_of_fst_eq d₁ d₂ h).exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← hrot]
      exact ih
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (d₁ d₂ : G.Dart),
      d₁.fst = a → d₂.fst = b → δ (faceOf M d₁) = δ (faceOf M d₂) := by
    intro a b p
    induction p with
    | nil => intro d₁ d₂ h1 h2; exact hfst d₁ d₂ (h1.trans h2.symm)
    | @cons a b c hab q ih =>
      intro d₁ d₂ h1 h2
      let dab : G.Dart := ⟨(a, b), hab⟩
      exact (hfst d₁ dab h1).trans ((hsymm dab).trans (ih dab.symm d₂ rfl h2))
  intro f₁ f₂
  obtain ⟨d₁, rfl⟩ := faceOf_surjective M f₁
  obtain ⟨d₂, rfl⟩ := faceOf_surjective M f₂
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst
  exact hwalk p d₁ d₂ rfl rfl

/-- Dual connectedness of each side of a `JordanPartition`: if `ψ : Face M → α` is invariant
across every non-cycle edge lying on side `s`, then `ψ` is constant on all faces of side `s`. -/
theorem JordanPartition.same_side_const_of_noncycle_eq {V α : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {M : PlanarMap G} {C : List V}
    (hC : IsSimpleCycleList G C) (J : JordanPartition M C) (s : Bool) (ψ : Face M → α)
    (hstep : ∀ d : G.Dart,
      (∀ (i : ℕ) (hi : i < C.length),
        d.edge ≠ s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) →
      J.faceSide (faceOf M d) = s →
      ψ (faceOf M d) = ψ (faceOf M d.symm)) :
    ∀ f₁ f₂ : Face M, J.faceSide f₁ = s → J.faceSide f₂ = s → ψ f₁ = ψ f₂ := by
  classical
  rw [isSimpleCycleList_iff] at hC
  have _ : Finite G.Dart := M.finite_dart
  set k := C.length
  have hk3 : 3 ≤ k := hC.1
  have hk0 : 0 < k := by omega
  let v : Fin k → V := fun i ↦ C[i.1]'i.2
  have hv_inj : Function.Injective v := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  let dFwd : Fin k → G.Dart := fun i ↦ ⟨(v i, v (cNext hk0 i)), hC.2.2 i.1 i.2⟩
  let dBwd : Fin k → G.Dart := fun i ↦ (dFwd i).symm
  have hd_not_cyc : ∀ d : G.Dart,
      (∀ i : Fin k, d ≠ dFwd i) → (∀ i : Fin k, d ≠ dBwd i) →
      ∀ (i : ℕ) (hi : i < k),
        d.edge ≠ s(C[i]'hi, C[(i + 1) % k]'(Nat.mod_lt _ hk0)) := by
    intro d hnf hnb i hi hedge
    have hpair := Sym2.eq_iff.mp hedge
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnf ⟨i, hi⟩ (by apply Dart.ext; exact Prod.ext h1 h2)
    · exact hnb ⟨i, hi⟩ (by apply Dart.ext; exact Prod.ext h1 h2)
  have hrot_cross : ∀ d : G.Dart,
      faceOf M (M.rot d) = faceOf M d.symm := fun d ↦ by
    have h1 : M.facePerm d.symm = M.rot d := by rw [M.facePerm_apply, Dart.symm_symm]
    rw [← h1, faceOf_facePerm]
  have hside_fwd : ∀ i : Fin k, J.faceSide (faceOf M (dFwd i)) = true := fun i ↦
    (J.cycle_dart_sides i.1 i.2 (hC.2.2 i.1 i.2)).1
  have hside_bwd : ∀ i : Fin k, J.faceSide (faceOf M (dBwd i)) = false := fun i ↦
    (J.cycle_dart_sides i.1 i.2 (hC.2.2 i.1 i.2)).2
  -- Stepping by `M.rot` along darts avoiding `dFwd` and `dBwd` preserves `faceSide` and `ψ`.
  have hrot_walk : ∀ (d₀ d₁ : G.Dart), d₀.fst = d₁.fst →
      (∀ j : Fin k, d₁ = dFwd j ∨ d₁ = dBwd j → True) →
      J.faceSide (faceOf M d₀) = s →
      (∃ t : ℕ, (M.rot ^ t) d₀ = d₁ ∧
        ∀ r : ℕ, r < t → (∀ j : Fin k, (M.rot ^ r) d₀ ≠ dFwd j ∧ (M.rot ^ r) d₀ ≠ dBwd j)) →
      ψ (faceOf M d₀) = ψ (faceOf M d₁) := by
    rintro d₀ d₁ _ _ hs₀ ⟨t, ht, havoid⟩
    have hind : ∀ r : ℕ, r ≤ t →
        J.faceSide (faceOf M ((M.rot ^ r) d₀)) = s ∧
        ψ (faceOf M ((M.rot ^ r) d₀)) = ψ (faceOf M d₀) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨hs₀, rfl⟩
      | succ r ih =>
        intro hr
        obtain ⟨hsr, hψr⟩ := ih (by omega)
        have hnc := hd_not_cyc ((M.rot ^ r) d₀)
          (fun j ↦ (havoid r (by omega) j).1) (fun j ↦ (havoid r (by omega) j).2)
        have hstep_rot : (M.rot ^ (r + 1)) d₀ = M.rot ((M.rot ^ r) d₀) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep_rot, hrot_cross]
        exact ⟨(J.noncycle_edge_same_side _ hnc).symm.trans hsr,
          (hstep _ hnc hsr).symm.trans hψr⟩
    rw [← ht]
    exact (hind t le_rfl).2.symm
  -- Helper: from `M.rot dA` to `dB` at `v i` avoiding `{dA, dB}` (the only cycle darts at `v i`).
  have hcyc_at_vi : ∀ (i : Fin k) (d : G.Dart), d.fst = v i →
      (∃ j : Fin k, d = dFwd j) ∨ (∃ j : Fin k, d = dBwd j) →
      d = dFwd i ∨ d = dBwd (cPrev hk0 i) := by
    intro i d hfst hc
    rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left; congr 1; exact hv_inj hfst
    · right; congr 1
      have h1 : cNext hk0 j = i := hv_inj hfst
      rw [← h1, cPrev_cNext]
  have hfirst_hit : ∀ (i : Fin k) (dA dB : G.Dart),
      dA.fst = v i → dB.fst = v i → dA ≠ dB →
      (∀ d : G.Dart, d.fst = v i → ((∃ j, d = dFwd j) ∨ (∃ j, d = dBwd j)) →
        d = dA ∨ d = dB) →
      J.faceSide (faceOf M (M.rot dA)) = s →
      J.faceSide (faceOf M dB) = s →
      J.faceSide (faceOf M dA) = !s →
      ψ (faceOf M (M.rot dA)) = ψ (faceOf M dB) := by
    intro i dA dB hAf hBf hne honly hsA hsB hsnA
    have hsc : M.rot.SameCycle (M.rot dA) dB :=
      M.sameCycle_of_fst_eq _ _ ((M.rot_fst dA).trans (hAf.trans hBf.symm))
    obtain ⟨t0, ht0⟩ := hsc.exists_nat_pow_eq
    -- Take the least `t` hitting `{dA, dB}`:
    have hex : ∃ t : ℕ, (M.rot ^ t) (M.rot dA) = dA ∨ (M.rot ^ t) (M.rot dA) = dB :=
      ⟨t0, Or.inr ht0⟩
    let t := Nat.find hex
    have ht_spec : (M.rot ^ t) (M.rot dA) = dA ∨ (M.rot ^ t) (M.rot dA) = dB := Nat.find_spec hex
    have havoid : ∀ r : ℕ, r < t →
        ∀ j : Fin k, (M.rot ^ r) (M.rot dA) ≠ dFwd j ∧ (M.rot ^ r) (M.rot dA) ≠ dBwd j := by
      intro r hr j
      have hmin := Nat.find_min hex hr
      push Not at hmin
      have hfst_r : ((M.rot ^ r) (M.rot dA)).fst = v i := by
        clear hmin hr; induction r with
        | zero => exact (M.rot_fst dA).trans hAf
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
      constructor <;> intro heq
      · rcases honly _ hfst_r (Or.inl ⟨j, heq⟩) with h1 | h2
        · exact hmin.1 h1
        · exact hmin.2 h2
      · rcases honly _ hfst_r (Or.inr ⟨j, heq⟩) with h1 | h2
        · exact hmin.1 h1
        · exact hmin.2 h2
    -- Show the first hit cannot be `dA` because `faceSide` stays `s` while `faceSide dA = !s`!
    have hside_t : J.faceSide (faceOf M ((M.rot ^ t) (M.rot dA))) = s := by
      have hind : ∀ r : ℕ, r ≤ t → J.faceSide (faceOf M ((M.rot ^ r) (M.rot dA))) = s := by
        intro r; induction r with
        | zero => intro _; exact hsA
        | succ r ih =>
          intro hr
          have hnc := hd_not_cyc ((M.rot ^ r) (M.rot dA))
            (fun j ↦ (havoid r (by omega) j).1) (fun j ↦ (havoid r (by omega) j).2)
          have hstep_rot : (M.rot ^ (r + 1)) (M.rot dA) = M.rot ((M.rot ^ r) (M.rot dA)) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [hstep_rot, hrot_cross]
          exact (J.noncycle_edge_same_side _ hnc).symm.trans (ih (by omega))
      exact hind t le_rfl
    rcases ht_spec with hitA | hitB
    · rw [hitA, hsnA] at hside_t
      cases s <;> simp at hside_t
    · exact hrot_walk (M.rot dA) dB ((M.rot_fst dA).trans (hAf.trans hBf.symm))
        (fun _ _ ↦ trivial) hsA ⟨t, hitB, havoid⟩
  -- Deduce that all boundary faces on side `s` share one common `ψ`-value `c₀`.
  let bDart : Fin k → G.Dart := fun i ↦ if s then dFwd i else dBwd i
  have hbDart_side : ∀ i : Fin k, J.faceSide (faceOf M (bDart i)) = s := fun i ↦ by
    cases s
    · simpa [bDart] using hside_bwd i
    · simpa [bDart] using hside_fwd i
  have hbDart_step : ∀ i : Fin k,
      ψ (faceOf M (bDart i)) = ψ (faceOf M (bDart (cPrev hk0 i))) := by
    intro i
    have hdne : dFwd i ≠ dBwd (cPrev hk0 i) := fun h ↦ by
      have hsnd := congrArg (fun d : G.Dart ↦ d.snd) h
      have h1 : v (cNext hk0 i) = v (cPrev hk0 i) := hsnd
      have h2 := hv_inj h1
      have h3 : cNext hk0 (cNext hk0 (cPrev hk0 i)) = cPrev hk0 i := by
        rw [cNext_cPrev, h2]
      exact cNext_cNext_ne_self hk3 (cPrev hk0 i) h3
    cases s
    · -- `s = false`: `bDart i = dBwd i`, `M.rot (dFwd i)` has face `faceOf M (dBwd i)`
      have h1 := hfirst_hit i (dFwd i) (dBwd (cPrev hk0 i)) rfl
        (by simp [dBwd, dFwd, cNext_cPrev]) hdne
        (fun d hd hc ↦ hcyc_at_vi i d hd hc)
        (by rw [hrot_cross]; exact hside_bwd i)
        (hside_bwd (cPrev hk0 i))
        (by simpa using hside_fwd i)
      simpa [bDart, hrot_cross, dBwd] using h1
    · -- `s = true`: `bDart i = dFwd i`, `M.rot (dBwd (cPrev i))` has `dFwd (cPrev i)`
      have h1 := hfirst_hit i (dBwd (cPrev hk0 i)) (dFwd i)
        (by simp [dBwd, dFwd, cNext_cPrev]) rfl hdne.symm
        (fun d hd hc ↦ (hcyc_at_vi i d hd hc).symm)
        (by rw [hrot_cross]; simpa [dBwd] using hside_fwd (cPrev hk0 i))
        (hside_fwd i)
        (by simpa using hside_bwd (cPrev hk0 i))
      simpa [bDart, hrot_cross, dBwd] using h1.symm
  let c₀ : α := ψ (faceOf M (bDart ⟨0, hk0⟩))
  have hbDart_const : ∀ i : Fin k, ψ (faceOf M (bDart i)) = c₀ := by
    intro i
    obtain ⟨n, hn⟩ := (cNextPerm_sameCycle hk0 ⟨0, hk0⟩ i).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep_n : ((cNextPerm hk0) ^ (n + 1)) ⟨0, hk0⟩ =
          cNext hk0 (((cNextPerm hk0) ^ n) ⟨0, hk0⟩) := by
        rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      rw [hstep_n, hbDart_step, cPrev_cNext]
      exact ih
  -- Compare `χ₁` and `χ₂` via `faceColor_sub_const_of_same_jump`!
  let χ₁ : Face M → ZMod 2 := fun f ↦ if J.faceSide f = s ∧ ψ f = c₀ then 1 else 0
  let χ₂ : Face M → ZMod 2 := fun f ↦ if J.faceSide f = s then 1 else 0
  have hsame : ∀ d : G.Dart,
      χ₁ (faceOf M d) - χ₁ (faceOf M d.symm) = χ₂ (faceOf M d) - χ₂ (faceOf M d.symm) := by
    intro d
    by_cases hf : ∃ i : Fin k, d = dFwd i
    · rcases hf with ⟨i, rfl⟩
      have h1 : χ₁ (faceOf M (dFwd i)) = χ₂ (faceOf M (dFwd i)) := by
        dsimp only [χ₁, χ₂]
        cases hs : s
        · simp [hside_fwd i]
        · have hψ : ψ (faceOf M (dFwd i)) = c₀ := by simpa [bDart, hs] using hbDart_const i
          simp [hside_fwd i, hψ]
      have h2 : χ₁ (faceOf M (dFwd i).symm) = χ₂ (faceOf M (dFwd i).symm) := by
        dsimp only [χ₁, χ₂]
        cases hs : s
        · have hψ : ψ (faceOf M (dBwd i)) = c₀ := by simpa [bDart, hs] using hbDart_const i
          simpa [dBwd] using (by simp [hside_bwd i, hψ] :
            (if J.faceSide (faceOf M (dBwd i)) = false ∧ ψ (faceOf M (dBwd i)) = c₀ then
              (1 : ZMod 2) else 0) =
            if J.faceSide (faceOf M (dBwd i)) = false then 1 else 0)
        · simp [show (dFwd i).symm = dBwd i from rfl, hside_bwd i]
      rw [h1, h2]
    · by_cases hb : ∃ i : Fin k, d = dBwd i
      · rcases hb with ⟨i, rfl⟩
        have h1 : χ₁ (faceOf M (dBwd i)) = χ₂ (faceOf M (dBwd i)) := by
          dsimp only [χ₁, χ₂]
          cases hs : s
          · have hψ : ψ (faceOf M (dBwd i)) = c₀ := by simpa [bDart, hs] using hbDart_const i
            simp [hside_bwd i, hψ]
          · simp [hside_bwd i]
        have h2 : χ₁ (faceOf M (dBwd i).symm) = χ₂ (faceOf M (dBwd i).symm) := by
          dsimp only [χ₁, χ₂]
          have hsym : (dBwd i).symm = dFwd i := Dart.symm_symm _
          rw [hsym]
          cases hs : s
          · simp [hside_fwd i]
          · have hψ : ψ (faceOf M (dFwd i)) = c₀ := by simpa [bDart, hs] using hbDart_const i
            simp [hside_fwd i, hψ]
        rw [h1, h2]
      · push Not at hf hb
        have hnc := hd_not_cyc d hf hb
        have hsd := J.noncycle_edge_same_side d hnc
        by_cases hds : J.faceSide (faceOf M d) = s
        · have hψ := hstep d hnc hds
          simp only [χ₁, χ₂, hds, ← hsd, hψ, sub_self]
        · simp only [χ₁, χ₂, hds, ← hsd, false_and, ↓reduceIte, sub_self]
  have hconst := faceColor_sub_const_of_same_jump hconn M χ₁ χ₂ hsame
  have h0 : χ₁ (faceOf M (bDart ⟨0, hk0⟩)) - χ₂ (faceOf M (bDart ⟨0, hk0⟩)) = 0 := by
    simp [χ₁, χ₂, hbDart_side ⟨0, hk0⟩, c₀]
  have hall : ∀ f : Face M, J.faceSide f = s → ψ f = c₀ := by
    intro f hfs
    have heq := (hconst f (faceOf M (bDart ⟨0, hk0⟩))).trans h0
    by_contra hne
    simp [χ₁, χ₂, hfs, hne] at heq
  intro f₁ f₂ h1 h2
  exact (hall f₁ h1).trans (hall f₂ h2).symm

end DualHomology

end Papers.arxiv_2607_13677
