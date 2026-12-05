module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.TropicalDuality

import Mathlib.Data.Fin.VecNotation

/-!
# Last-Passage Percolation (LPP) Paths and Hit-Chain Extraction

This module proves Penrose's last-passage percolation (LPP) path-weight characterization
(`eq:LPP_characterization`) for autonomous next-arrival processes on any irreflexive finite
neighbor map, both for discrete chronological update sequences `xs : List V` and for continuous-time
piecewise-constant paths `γ : ℝ → V` on `[0, t]`:

* `UpdatePath`, `UpdatePath.weight`, `applyUpdates_seedProfile_eq_iff`,
  `le_applyUpdates_seedProfile_iff`, `applyUpdates_seedProfile_eq_sSup`: discrete forward paths and
  the exact equality `applyUpdates adj xs (seedProfile u) v = sup_p p.weight`.
* `HitChain`, `UpdatePath.hitPairs`, `UpdatePath.exists_hitChain_of_le_weight`,
  `UpdatePath.exists_hitChain_of_le_dist`: extraction of a `k`-step hit chain in `xs` from any
  path of weight `≥ k` or endpoint distance `≥ k`.
* `ValidRingTimes`, `LatticePath`, `LatticePath.weight`,
  `applyUpdates_seedProfile_eq_sSup_latticePath`: piecewise-constant paths `γ : ℝ → V` on `[0, t]`
  matching the discrete LPP supremum.

## Main declarations

* `Papers.«arxiv-2609.24056».UpdatePath`,
  `Papers.«arxiv-2609.24056».applyUpdates_seedProfile_eq_iff`,
  `Papers.«arxiv-2609.24056».le_applyUpdates_seedProfile_iff`,
  `Papers.«arxiv-2609.24056».applyUpdates_seedProfile_eq_sSup`
* `Papers.«arxiv-2609.24056».HitChain`,
  `Papers.«arxiv-2609.24056».UpdatePath.exists_hitChain_of_le_weight`,
  `Papers.«arxiv-2609.24056».UpdatePath.exists_hitChain_of_le_dist`
* `Papers.«arxiv-2609.24056».ValidRingTimes`, `Papers.«arxiv-2609.24056».LatticePath`,
  `Papers.«arxiv-2609.24056».applyUpdates_seedProfile_eq_sSup_latticePath`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `eq:LPP_characterization` (L205–211, Penrose Lemma 4.1)
- Path-hit extraction in proof of `lemma:path_bounds` (L221–232).
-/

public section

namespace Papers.arxiv_2609_24056

/-! ### Discrete forward LPP paths -/

section DiscreteLPP

variable {V : Type*}

/-- Discrete forward lattice path along an ordered list of clock-ring sites `xs : List V`,
starting at `u` and ending at `v`: at each update `(x)`, a path currently at `x` either passes
through `(x)` gaining weight `+1` (`pass`) or jumps laterally to a neighbor `y ∈ adj x` with no
weight gain (`jump`), while paths not at `x` stay put (`idle`). -/
inductive UpdatePath (adj : V → Finset V) : V → List V → V → Type _
  | nil {u : V} : UpdatePath adj u [] u
  | pass {x : V} {xs : List V} {v : V} :
      UpdatePath adj x xs v → UpdatePath adj x (x :: xs) v
  | idle {u x : V} (hux : u ≠ x) {xs : List V} {v : V} :
      UpdatePath adj u xs v → UpdatePath adj u (x :: xs) v
  | jump {x y : V} (hy : y ∈ adj x) {xs : List V} {v : V} :
      UpdatePath adj y xs v → UpdatePath adj x (x :: xs) v

/-- Weight `W(p)` of a discrete forward path: the number of `pass` updates traversed. -/
def UpdatePath.weight {adj : V → Finset V} {u : V} {xs : List V} {v : V} :
    UpdatePath adj u xs v → ℕ
  | .nil => 0
  | .pass rest => rest.weight + 1
  | .idle _ rest => rest.weight
  | .jump _ rest => rest.weight

/-- The weight of `UpdatePath.nil` is `0`. -/
@[simp, grind =]
theorem UpdatePath.weight_nil {adj : V → Finset V} {u : V} :
    (UpdatePath.nil (adj := adj) (u := u)).weight = 0 := by rfl

/-- The weight of `UpdatePath.pass` increments by `1`. -/
@[simp, grind =]
theorem UpdatePath.weight_pass {adj : V → Finset V} {x : V} {xs : List V} {v : V}
    (rest : UpdatePath adj x xs v) :
    (UpdatePath.pass rest).weight = rest.weight + 1 := by rfl

/-- The weight of `UpdatePath.idle` is unchanged. -/
@[simp, grind =]
theorem UpdatePath.weight_idle {adj : V → Finset V} {u x : V} (hux : u ≠ x) {xs : List V} {v : V}
    (rest : UpdatePath adj u xs v) :
    (UpdatePath.idle hux rest).weight = rest.weight := by rfl

/-- The weight of `UpdatePath.jump` is unchanged. -/
@[simp, grind =]
theorem UpdatePath.weight_jump {adj : V → Finset V} {x y : V} (hy : y ∈ adj x)
    {xs : List V} {v : V} (rest : UpdatePath adj y xs v) :
    (UpdatePath.jump hy rest).weight = rest.weight := by rfl

private theorem updatePath_nil_eq {adj : V → Finset V} {u v : V}
    (p : UpdatePath adj u [] v) : u = v := by
  cases p; rfl

private theorem natCast_eq_some : ∀ n : ℕ, (n : WithBot ℕ) = WithBot.some n
  | 0 => rfl
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_some n]; rfl

/-- **Combinatorial LPP Characterization (`eq:LPP_characterization`)**: for any irreflexive
neighbor relation `adj`, starting site `u`, update sequence `xs`, and target `v`,
`applyUpdates adj xs (seedProfile u) v` equals the maximum weight of a discrete forward path
from `u` to `v` along `xs` (or `⊥` if none exists). -/
theorem applyUpdates_seedProfile_eq_iff [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) (xs : List V) (u v : V) :
    (∀ w : ℕ, applyUpdates adj xs (seedProfile (α := ℕ) u) v ≤ (w : WithBot ℕ) ↔
      ∀ p : UpdatePath adj u xs v, p.weight ≤ w) ∧
    (applyUpdates adj xs (seedProfile (α := ℕ) u) v = ⊥ ↔ IsEmpty (UpdatePath adj u xs v)) := by
  induction xs generalizing u with
  | nil =>
    by_cases huv : v = u
    · subst huv
      simp only [applyUpdates_nil, seedProfile_self]
      refine ⟨fun w ↦ ⟨fun _ p ↦ ?_, fun h ↦ ?_⟩,
        ⟨fun h ↦ absurd h (by simp), fun he ↦ (he.false UpdatePath.nil).elim⟩⟩
      · cases p
        exact Nat.zero_le w
      · have h0 := h UpdatePath.nil
        simp only [UpdatePath.weight_nil] at h0
        change ((0 : ℕ) : WithBot ℕ) ≤ (w : WithBot ℕ)
        exact Nat.cast_le.mpr h0
    · simp only [applyUpdates_nil, seedProfile_of_ne huv, bot_le, true_iff]
      exact ⟨fun _ p ↦ (huv (updatePath_nil_eq p).symm).elim,
        ⟨fun p ↦ huv (updatePath_nil_eq p).symm⟩⟩
  | cons x xs ih =>
    by_cases hux : u = x
    · subst hux
      have hna : naUpdate adj u (seedProfile (α := ℕ) u) =
          (fun z ↦ seedProfile (α := ℕ) u z + 1) ⊔
            ((adj u).sup fun y ↦ seedProfile (α := ℕ) y) := by
        ext z
        rw [Pi.sup_apply, Finset.sup_apply]
        by_cases hzu : z = u
        · subst hzu
          have hbot : (adj z).sup (fun y ↦ seedProfile (α := ℕ) y z) = ⊥ := by
            rw [← le_bot_iff]
            refine Finset.sup_le fun y hy ↦ ?_
            have hyz : z ≠ y := fun h ↦ hirr z (h ▸ hy)
            simp [hyz]
          simp [hbot]
        · by_cases hadj : z ∈ adj u
          · have hsup : (adj u).sup (fun y ↦ seedProfile (α := ℕ) y z) = (0 : WithBot ℕ) := by
              apply le_antisymm
              · refine Finset.sup_le fun y _ ↦ ?_
                by_cases hyz : z = y
                · subst hyz; simp
                · simp [hyz]
              · calc (0 : WithBot ℕ) = seedProfile z z := (seedProfile_self z).symm
                  _ ≤ (adj u).sup (fun y ↦ seedProfile (α := ℕ) y z) :=
                    Finset.le_sup (f := fun y ↦ seedProfile (α := ℕ) y z) hadj
            simp [naUpdate_of_mem adj hirr hadj, hzu, hsup]
          · have hbot : (adj u).sup (fun y ↦ seedProfile (α := ℕ) y z) = ⊥ := by
              rw [← le_bot_iff]
              refine Finset.sup_le fun y hy ↦ ?_
              have hyz : z ≠ y := by rintro rfl; exact hadj hy
              simp [hyz]
            simp [naUpdate_of_notMem adj hzu hadj, hzu, hbot]
      have hdecomp : applyUpdates adj (u :: xs) (seedProfile (α := ℕ) u) v =
          max (applyUpdates adj xs (seedProfile (α := ℕ) u) v + 1)
            ((adj u).sup fun y ↦ applyUpdates adj xs (seedProfile (α := ℕ) y) v) := by
        rw [applyUpdates_cons, hna, applyUpdates_sup, applyUpdates_add_const,
          applyUpdates_finset_sup, Pi.sup_apply, Finset.sup_apply]
      constructor
      · intro w
        rw [hdecomp, max_le_iff, Finset.sup_le_iff]
        constructor
        · rintro ⟨hle1, hle2⟩ p
          cases p with
          | pass rest =>
            simp only [UpdatePath.weight_pass]
            cases hval : applyUpdates adj xs (seedProfile (α := ℕ) u) v with
            | bot => exact ((ih u).2.mp hval).false rest |>.elim
            | coe m =>
              rw [hval, natCast_eq_some w] at hle1
              have hm1 : m + 1 ≤ w := WithBot.coe_le_coe.mp hle1
              have hle' := ((ih u).1 m).mp (by rw [hval, natCast_eq_some m]) rest
              omega
          | idle hne _ => exact (hne rfl).elim
          | jump hy rest =>
            simp only [UpdatePath.weight_jump]
            exact ((ih _).1 w).mp (hle2 _ hy) rest
        · intro hp
          constructor
          · cases hval : applyUpdates adj xs (seedProfile (α := ℕ) u) v with
            | bot => simp
            | coe m =>
              cases w with
              | zero =>
                have hne : Nonempty (UpdatePath adj u xs v) :=
                  not_isEmpty_iff.mp (fun he ↦ by
                    have := ((ih u).2.mpr he)
                    rw [hval] at this; exact WithBot.coe_ne_bot this)
                rcases hne with ⟨rest⟩
                have h0 := hp (UpdatePath.pass rest)
                simp at h0
              | succ w' =>
                have hrest : ∀ rest : UpdatePath adj u xs v, rest.weight ≤ w' := fun rest ↦ by
                  have hw' := hp (UpdatePath.pass rest)
                  simp only [UpdatePath.weight_pass] at hw'
                  omega
                have hle := ((ih u).1 w').mpr hrest
                rw [hval, natCast_eq_some w'] at hle
                have hm : m ≤ w' := WithBot.coe_le_coe.mp hle
                rw [← natCast_eq_some m, ← Nat.cast_succ, Nat.cast_le]
                omega
          · intro y hy
            exact ((ih y).1 w).mpr (fun rest ↦ hp (UpdatePath.jump hy rest))
      · rw [hdecomp]
        constructor
        · intro hbot
          have h1 : applyUpdates adj xs (seedProfile (α := ℕ) u) v + 1 = ⊥ :=
            eq_bot_iff.mpr ((le_max_left _ _).trans hbot.le)
          rw [WithBot.add_eq_bot] at h1
          rcases h1 with h1 | h1bot
          · have h2 : ∀ y ∈ adj u, applyUpdates adj xs (seedProfile (α := ℕ) y) v = ⊥ :=
              fun y hy ↦ eq_bot_iff.mpr
                ((Finset.le_sup hy).trans ((le_max_right _ _).trans hbot.le))
            refine ⟨fun p ↦ ?_⟩
            cases p with
            | pass rest => exact ((ih u).2.mp h1).false rest
            | idle hne _ => exact hne rfl
            | jump hy rest => exact ((ih _).2.mp (h2 _ hy)).false rest
          · exact absurd h1bot (by simp)
        · intro he
          have h1 : applyUpdates adj xs (seedProfile (α := ℕ) u) v = ⊥ :=
            ((ih u).2.mpr ⟨fun rest ↦ he.false (UpdatePath.pass rest)⟩)
          have h2 : (adj u).sup (fun y ↦ applyUpdates adj xs (seedProfile (α := ℕ) y) v) = ⊥ := by
            rw [← le_bot_iff]
            refine Finset.sup_le fun y hy ↦ ?_
            rw [((ih y).2.mpr ⟨fun rest ↦ he.false (UpdatePath.jump hy rest)⟩)]
          rw [h1, h2]; simp
    · rw [applyUpdates_cons, naUpdate_seedProfile_of_ne adj (Ne.symm hux)]
      have h1 := (ih u).1
      have h2 := (ih u).2
      refine ⟨fun w ↦ (h1 w).trans ?_, h2.trans ?_⟩
      · exact ⟨fun h p ↦ by
          cases p with
          | pass _ => exact (hux rfl).elim
          | idle _ rest => exact h rest
          | jump _ _ => exact (hux rfl).elim,
          fun h rest ↦ h (UpdatePath.idle hux rest)⟩
      · exact ⟨fun h ↦ ⟨fun p ↦ by
          cases p with
          | pass _ => exact (hux rfl).elim
          | idle _ rest => exact h.false rest
          | jump _ _ => exact (hux rfl).elim⟩,
          fun h ↦ ⟨fun rest ↦ h.false (UpdatePath.idle hux rest)⟩⟩

/-- Existence characterization of `(k : WithBot ℕ) ≤ applyUpdates adj xs (seedProfile u) v`:
there exists a discrete forward path `p : UpdatePath adj u xs v` of weight `≥ k`. -/
theorem le_applyUpdates_seedProfile_iff [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) (xs : List V) (u v : V) (k : ℕ) :
    (k : WithBot ℕ) ≤ applyUpdates adj xs (seedProfile (α := ℕ) u) v ↔
      ∃ p : UpdatePath adj u xs v, k ≤ p.weight := by
  have hiff := applyUpdates_seedProfile_eq_iff hirr xs u v
  cases k with
  | zero =>
    constructor
    · intro hle
      have hne : ¬ IsEmpty (UpdatePath adj u xs v) := fun he ↦ by
        rw [hiff.2.mpr he] at hle; exact absurd hle (by simp)
      rcases not_isEmpty_iff.mp hne with ⟨p⟩
      exact ⟨p, Nat.zero_le _⟩
    · rintro ⟨p, _⟩
      by_contra hlt
      push Not at hlt
      have hbot : applyUpdates adj xs (seedProfile (α := ℕ) u) v = ⊥ :=
        WithBot.lt_zero_iff_eq_bot.mp hlt
      exact (hiff.2.mp hbot).false p
  | succ k' =>
    constructor
    · intro hle
      by_contra! hlt
      have hle' := (hiff.1 k').mpr (fun p ↦ Nat.lt_succ_iff.mp (hlt p))
      have hle'' := hle.trans hle'
      rw [Nat.cast_le] at hle''
      omega
    · rintro ⟨p, hp⟩
      by_contra! hlt
      have hle' : applyUpdates adj xs (seedProfile (α := ℕ) u) v ≤ (k' : WithBot ℕ) := by
        cases hv : applyUpdates adj xs (seedProfile (α := ℕ) u) v with
        | bot => exact bot_le
        | coe m =>
          rw [hv, natCast_eq_some (k' + 1), WithBot.coe_lt_coe] at hlt
          rw [natCast_eq_some k', WithBot.coe_le_coe]; omega
      have hp' := (hiff.1 k').mp hle' p
      omega

/-- Every discrete forward path `p : UpdatePath adj u xs v` has `p.weight ≤ xs.length`. -/
theorem UpdatePath.weight_le_length {adj : V → Finset V} {u : V} {xs : List V} {v : V}
    (p : UpdatePath adj u xs v) : p.weight ≤ xs.length := by
  induction p with
  | nil => simp
  | pass rest ih => simp only [UpdatePath.weight_pass, List.length_cons]; omega
  | idle _ rest ih => simp only [UpdatePath.weight_idle, List.length_cons]; omega
  | jump _ rest ih => simp only [UpdatePath.weight_jump, List.length_cons]; omega

/-- Exact supremum equality (`eq:LPP_characterization`) for discrete update sequences:
`applyUpdates adj xs (seedProfile u) v =
sSup (Set.range fun p : UpdatePath adj u xs v ↦ (p.weight : WithBot ℕ))`. -/
theorem applyUpdates_seedProfile_eq_sSup [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) (xs : List V) (u v : V) :
    applyUpdates adj xs (seedProfile (α := ℕ) u) v =
      sSup (Set.range fun p : UpdatePath adj u xs v ↦ (p.weight : WithBot ℕ)) := by
  have hiff := applyUpdates_seedProfile_eq_iff hirr xs u v
  by_cases hempty : IsEmpty (UpdatePath adj u xs v)
  · rw [hiff.2.mpr hempty, Set.range_eq_empty, csSup_empty]
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hempty
    have hbdd : BddAbove (Set.range fun p : UpdatePath adj u xs v ↦ (p.weight : WithBot ℕ)) :=
      ⟨(xs.length : WithBot ℕ), by
        rintro _ ⟨p, rfl⟩
        exact Nat.cast_le.mpr p.weight_le_length⟩
    have hval : ∃ m : ℕ, applyUpdates adj xs (seedProfile (α := ℕ) u) v = (m : WithBot ℕ) := by
      cases hv : applyUpdates adj xs (seedProfile (α := ℕ) u) v with
      | bot => exact ((hiff.2.mp hv).false p₀).elim
      | coe m => exact ⟨m, rfl⟩
    rcases hval with ⟨m, hm⟩
    rw [hm]
    apply le_antisymm
    · obtain ⟨p, hp⟩ := (le_applyUpdates_seedProfile_iff hirr xs u v m).mp (by rw [hm])
      exact le_trans (Nat.cast_le.mpr hp) (le_csSup hbdd ⟨p, rfl⟩)
    · refine csSup_le ⟨_, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact Nat.cast_le.mpr (((hiff.1 m).mp (by rw [hm])) p)

end DiscreteLPP

/-! ### Hit-chain extraction for path bounds -/

section HitChainExtraction

variable {V : Type*}

/-- Step-adjacency sequence of `k` sites along `xs` starting at `u` and stepping in
`insert s (adj s)`. -/
structure HitChain [DecidableEq V] (adj : V → Finset V) (u : V) (xs : List V) (k : ℕ) where
  /-- Strictly increasing update indices in `xs` visited by the hit chain. -/
  indices : Fin k → Fin xs.length
  /-- Lattice sites visited at the hit-chain indices. -/
  sites : Fin k → V
  strictMono : StrictMono indices
  get_eq : ∀ i : Fin k, xs.get (indices i) = sites i
  head_eq : (hk : 0 < k) → sites ⟨0, hk⟩ = u
  step_mem : ∀ i : ℕ, (hi : i + 1 < k) →
    sites ⟨i + 1, hi⟩ ∈ insert (sites ⟨i, Nat.lt_of_succ_lt hi⟩)
      (adj (sites ⟨i, Nat.lt_of_succ_lt hi⟩))

/-- Ordered list of `(index, site)` pairs where an `UpdatePath` hits an update (either `.pass` or
`.jump`). -/
def UpdatePath.hitPairs {adj : V → Finset V} {u : V} {xs : List V} {v : V} :
    UpdatePath adj u xs v → List (ℕ × V)
  | .nil => []
  | .pass (x := x) rest => (0, x) :: rest.hitPairs.map (fun p ↦ (p.1 + 1, p.2))
  | .idle _ rest => rest.hitPairs.map (fun p ↦ (p.1 + 1, p.2))
  | .jump (x := x) _ rest => (0, x) :: rest.hitPairs.map (fun p ↦ (p.1 + 1, p.2))

/-- Weight of an `UpdatePath` is bounded by the number of hit pairs. -/
theorem UpdatePath.weight_le_length_hitPairs {adj : V → Finset V} {u : V} {xs : List V} {v : V}
    (p : UpdatePath adj u xs v) : p.weight ≤ p.hitPairs.length := by
  induction p with
  | nil => simp [UpdatePath.hitPairs]
  | pass rest ih => simp [UpdatePath.hitPairs]; omega
  | idle _ rest ih =>
    simp only [UpdatePath.hitPairs, UpdatePath.weight_idle, List.length_map]; exact ih
  | jump _ rest ih => simp [UpdatePath.hitPairs]; omega

/-- Graph-metric bound along an `UpdatePath`: any `distFun` with `distFun x x = 0`, triangle
inequality, and `distFun x y ≤ 1` for `y ∈ adj x` satisfies `distFun u v ≤ p.hitPairs.length`. -/
theorem UpdatePath.dist_le_length_hitPairs {adj : V → Finset V} (distFun : V → V → ℕ)
    (hself : ∀ x, distFun x x = 0)
    (htri : ∀ x y z, distFun x z ≤ distFun x y + distFun y z)
    (hadj : ∀ x y, y ∈ adj x → distFun x y ≤ 1)
    {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v) :
    distFun u v ≤ p.hitPairs.length := by
  induction p with
  | nil => simp [hself, UpdatePath.hitPairs]
  | pass rest ih => simp only [UpdatePath.hitPairs, List.length_cons, List.length_map]; omega
  | idle _ rest ih => simp only [UpdatePath.hitPairs, List.length_map]; exact ih
  | @jump x y hy _ v' rest ih =>
    simp only [UpdatePath.hitPairs, List.length_cons, List.length_map]
    have hxy := hadj x y hy
    have htr := htri x y v'
    omega

/-- Structural invariants on `UpdatePath.hitPairs`: valid indices matching `xs`, strictly
increasing first coordinates, starting at `u`, and consecutive sites in `insert s (adj s)`. -/
theorem UpdatePath.hitPairs_spec [DecidableEq V] {adj : V → Finset V} {u : V} {xs : List V} {v : V}
    (p : UpdatePath adj u xs v) :
    (∀ q ∈ p.hitPairs, ∃ h : q.1 < xs.length, xs[q.1] = q.2) ∧
    (p.hitPairs.map Prod.fst).Pairwise (· < ·) ∧
    (∀ hne : p.hitPairs ≠ [], (p.hitPairs.head hne).2 = u) ∧
    (∀ i : ℕ, (hi : i + 1 < p.hitPairs.length) →
      p.hitPairs[i + 1].2 ∈ insert (p.hitPairs[i].2) (adj p.hitPairs[i].2)) := by
  induction p with
  | nil => simp [UpdatePath.hitPairs]
  | @pass x xs' v' rest ih =>
    rcases ih with ⟨hidx, hpws, hhead, hstep⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [UpdatePath.hitPairs, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨q', hq', rfl⟩
      · exact ⟨Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨h', heq⟩ := hidx q' hq'
        exact ⟨Nat.succ_lt_succ h', heq⟩
    · simp only [UpdatePath.hitPairs, List.map_cons, List.map_map, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [List.mem_map, Function.comp_apply] at ha
        rcases ha with ⟨q', _, rfl⟩
        exact Nat.zero_lt_succ _
      · rw [show (Prod.fst ∘ fun p : ℕ × V ↦ (p.1 + 1, p.2)) = (· + 1) ∘ Prod.fst from rfl,
          ← List.map_map, List.pairwise_map]
        exact hpws.imp (fun h ↦ Nat.succ_lt_succ h)
    · intro _; rfl
    · intro i hi
      simp only [UpdatePath.hitPairs] at hi ⊢
      cases i with
      | zero =>
        simp only [List.length_cons, List.length_map] at hi
        have hne : rest.hitPairs ≠ [] := by
          intro heq; rw [heq] at hi; simp at hi
        simp only [List.getElem_cons_succ, List.getElem_map]
        have h0 : rest.hitPairs[0] = rest.hitPairs.head hne := (List.head_eq_getElem_zero hne).symm
        rw [h0, hhead hne]
        exact Finset.mem_insert_self _ _
      | succ i' =>
        simp only [List.length_cons, List.length_map] at hi
        have hi' : i' + 1 < rest.hitPairs.length := Nat.lt_of_succ_lt_succ hi
        simpa [List.getElem_cons_succ, List.getElem_map] using hstep i' hi'
  | @idle u x hux xs' v' rest ih =>
    rcases ih with ⟨hidx, hpws, hhead, hstep⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [UpdatePath.hitPairs, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩
      obtain ⟨h', heq⟩ := hidx q' hq'
      exact ⟨Nat.succ_lt_succ h', heq⟩
    · simp only [UpdatePath.hitPairs, List.map_map]
      rw [show (Prod.fst ∘ fun p : ℕ × V ↦ (p.1 + 1, p.2)) = (· + 1) ∘ Prod.fst from rfl,
        ← List.map_map, List.pairwise_map]
      exact hpws.imp (fun h ↦ Nat.succ_lt_succ h)
    · intro hne
      have hne' : rest.hitPairs ≠ [] := by
        intro heq; apply hne; simp [UpdatePath.hitPairs, heq]
      simp only [UpdatePath.hitPairs, List.head_eq_getElem_zero, List.getElem_map]
      rw [← List.head_eq_getElem_zero hne']
      exact hhead hne'
    · intro i hi
      simp only [UpdatePath.hitPairs, List.length_map] at hi
      simpa [UpdatePath.hitPairs, List.getElem_map] using hstep i hi
  | @jump x y hy xs' v' rest ih =>
    rcases ih with ⟨hidx, hpws, hhead, hstep⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [UpdatePath.hitPairs, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨q', hq', rfl⟩
      · exact ⟨Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨h', heq⟩ := hidx q' hq'
        exact ⟨Nat.succ_lt_succ h', heq⟩
    · simp only [UpdatePath.hitPairs, List.map_cons, List.map_map, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [List.mem_map, Function.comp_apply] at ha
        rcases ha with ⟨q', _, rfl⟩
        exact Nat.zero_lt_succ _
      · rw [show (Prod.fst ∘ fun p : ℕ × V ↦ (p.1 + 1, p.2)) = (· + 1) ∘ Prod.fst from rfl,
          ← List.map_map, List.pairwise_map]
        exact hpws.imp (fun h ↦ Nat.succ_lt_succ h)
    · intro _; rfl
    · intro i hi
      simp only [UpdatePath.hitPairs] at hi ⊢
      cases i with
      | zero =>
        simp only [List.length_cons, List.length_map] at hi
        have hne : rest.hitPairs ≠ [] := by
          intro heq; rw [heq] at hi; simp at hi
        simp only [List.getElem_cons_succ, List.getElem_map]
        have h0 : rest.hitPairs[0] = rest.hitPairs.head hne := (List.head_eq_getElem_zero hne).symm
        rw [h0, hhead hne]
        exact Finset.mem_insert_of_mem hy
      | succ i' =>
        simp only [List.length_cons, List.length_map] at hi
        have hi' : i' + 1 < rest.hitPairs.length := Nat.lt_of_succ_lt_succ hi
        simpa [List.getElem_cons_succ, List.getElem_map] using hstep i' hi'

/-- Extract a `HitChain adj u xs k` from any `UpdatePath` whose `hitPairs` has length `≥ k`. -/
theorem UpdatePath.exists_hitChain_of_le_length_hitPairs [DecidableEq V] {adj : V → Finset V}
    {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v) {k : ℕ}
    (hk : k ≤ p.hitPairs.length) : Nonempty (HitChain adj u xs k) := by
  obtain ⟨hidx, hpws, hhead, hstep⟩ := p.hitPairs_spec
  have hlt : ∀ i : Fin k, p.hitPairs[i.1].1 < xs.length := fun i ↦
    (hidx _ (List.getElem_mem (lt_of_lt_of_le i.2 hk))).1
  refine ⟨⟨fun i ↦ ⟨p.hitPairs[i.1].1, hlt i⟩, fun i ↦ p.hitPairs[i.1].2, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have hi : i.1 < (p.hitPairs.map Prod.fst).length := by
      simpa using lt_of_lt_of_le i.2 hk
    have hj : j.1 < (p.hitPairs.map Prod.fst).length := by
      simpa using lt_of_lt_of_le j.2 hk
    have hp := List.pairwise_iff_getElem.mp hpws i.1 j.1 hi hj hij
    simpa [Fin.lt_def] using hp
  · intro i
    simpa [List.get_eq_getElem] using (hidx _ (List.getElem_mem (lt_of_lt_of_le i.2 hk))).2
  · intro hk0
    have hne : p.hitPairs ≠ [] := by
      intro heq; rw [heq] at hk; simp at hk; omega
    simpa [List.head_eq_getElem_zero hne] using hhead hne
  · intro i hi
    exact hstep i (lt_of_lt_of_le hi hk)

/-- Any path of weight `≥ k` produces a `HitChain adj u xs k`. -/
theorem UpdatePath.exists_hitChain_of_le_weight [DecidableEq V] {adj : V → Finset V} {u : V}
    {xs : List V} {v : V} (p : UpdatePath adj u xs v) {k : ℕ} (hk : k ≤ p.weight) :
    Nonempty (HitChain adj u xs k) :=
  p.exists_hitChain_of_le_length_hitPairs (hk.trans p.weight_le_length_hitPairs)

/-- Any path from `u` to `v` with `distFun u v ≥ k` produces a `HitChain adj u xs k`. -/
theorem UpdatePath.exists_hitChain_of_le_dist [DecidableEq V] {adj : V → Finset V}
    (distFun : V → V → ℕ)
    (hself : ∀ x, distFun x x = 0)
    (htri : ∀ x y z, distFun x z ≤ distFun x y + distFun y z)
    (hadj : ∀ x y, y ∈ adj x → distFun x y ≤ 1)
    {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v) {k : ℕ}
    (hk : k ≤ distFun u v) : Nonempty (HitChain adj u xs k) :=
  p.exists_hitChain_of_le_length_hitPairs
    (hk.trans (p.dist_le_length_hitPairs distFun hself htri hadj))

end HitChainExtraction

/-! ### Continuous-time piecewise-constant LPP paths -/

section ContinuousLPP

variable {V : Type*}

/-- Predicate that a finite list of ring timestamps `s₀ :: ... :: s_{m-1}` is strictly positive,
strictly increasing, and bounded above by `t`. -/
def ValidRingTimes (t : ℝ) (rings : List (ℝ × V)) : Prop :=
  (∀ r ∈ rings, 0 < r.1 ∧ r.1 ≤ t) ∧ (rings.map Prod.fst).Pairwise (· < ·)

/-- Unfolding characterization of `ValidRingTimes`. -/
theorem validRingTimes_iff (t : ℝ) (rings : List (ℝ × V)) :
    ValidRingTimes t rings ↔
      (∀ r ∈ rings, 0 < r.1 ∧ r.1 ≤ t) ∧ (rings.map Prod.fst).Pairwise (· < ·) := by rfl

/-- Continuous-time piecewise-constant forward lattice path `γ : ℝ → V` on `[0, t]` relative to
an ordered ring list `rings : List (ℝ × V)`, starting at `γ 0 = u` and ending at `γ t = v`,
where `γ` stays constant between ring times and at each `(s, x)` either jumps laterally to a
neighbor `y ∈ adj x` or remains at `x` (gaining `+1` weight). -/
structure LatticePath [DecidableEq V] (adj : V → Finset V) (rings : List (ℝ × V))
    (t : ℝ) (u v : V) where
  /-- Piecewise-constant continuous-time path map `[0, t] → V`. -/
  toFun : ℝ → V
  start_eq : toFun 0 = u
  end_eq : toFun t = v
  /-- Discrete sequence of lattice states between consecutive clock rings. -/
  states : Fin (rings.length + 1) → V
  states_zero : states 0 = u
  states_last : states (Fin.last rings.length) = v
  step_valid : ∀ i : Fin rings.length,
    let x := rings[i.1].2
    let prev := states ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let next := states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (prev = x → next ∈ insert x (adj x)) ∧ (prev ≠ x → next = prev)
  piecewise_const_init : ∀ r : ℝ, 0 ≤ r →
    (∀ h0 : 0 < rings.length, r < rings[0].1) → toFun r = states 0
  piecewise_const_mid : ∀ i : Fin rings.length, ∀ r : ℝ,
    rings[i.1].1 ≤ r →
    (∀ hnext : i.1 + 1 < rings.length, r < rings[i.1 + 1].1) →
    toFun r = states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

instance [DecidableEq V] {adj : V → Finset V} {rings : List (ℝ × V)} {t : ℝ} {u v : V} :
    CoeFun (LatticePath adj rings t u v) (fun _ ↦ ℝ → V) :=
  ⟨LatticePath.toFun⟩

/-- Weight `W(γ)` of a continuous-time `LatticePath`: the number of rings `(s_i, x_i)` passed
through (`states i = x_i` and `states (i + 1) = x_i`). -/
def LatticePath.weight [DecidableEq V] {adj : V → Finset V} {rings : List (ℝ × V)} {t : ℝ}
    {u v : V} (γ : LatticePath adj rings t u v) : ℕ :=
  (Finset.univ.filter fun i : Fin rings.length ↦
    γ.states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = rings[i.1].2 ∧
    γ.states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = rings[i.1].2).card

/-- Every continuous-time `LatticePath` has `γ.weight ≤ rings.length`. -/
theorem LatticePath.weight_le_length [DecidableEq V] {adj : V → Finset V}
    {rings : List (ℝ × V)} {t : ℝ} {u v : V} (γ : LatticePath adj rings t u v) :
    γ.weight ≤ rings.length :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin rings.length)

/-- Helper: split a `Fin (n + 1)` filter cardinality into index `0` and `Fin.succ`. -/
private theorem card_filter_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (Finset.univ.filter fun i : Fin n ↦ P i.succ).card := by
  let succEmb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ P i)
      ((Finset.univ.filter fun i : Fin n ↦ P i.succ).map succEmb) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, succEmb] at hx2
    rcases hx2 with ⟨y, _, hy⟩
    rw [hx1.1] at hy
    exact Fin.succ_ne_zero y hy
  have hunion : Finset.univ.filter P =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ P i) ∪
      ((Finset.univ.filter fun i : Fin n ↦ P i.succ).map succEmb) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, succEmb]
    cases x using Fin.cases with
    | zero =>
      refine ⟨fun hx ↦ Or.inl ⟨rfl, hx⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, hx⟩ | ⟨y, _, hy⟩
      · exact hx
      · exact (Fin.succ_ne_zero y hy).elim
    | succ j =>
      refine ⟨fun hx ↦ Or.inr ⟨j, hx, rfl⟩, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨y, hy, hyj⟩
      · exact (Fin.succ_ne_zero j h0).elim
      · rw [← Fin.succ_inj.mp hyj]; exact hy
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  congr 1
  by_cases hp : P 0
  · rw [ite_eq_left hp]
    have hsing : (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ P i) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hp⟩⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right hp]
    have hemp : (Finset.univ.filter fun i : Fin (n + 1) ↦ i = 0 ∧ P i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl, h⟩; exact hp h
    rw [hemp, Finset.card_empty]

/-- Existence of an `UpdatePath` matching a valid transition state array `states`. -/
private theorem exists_updatePath_of_states [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) (xs : List V) (u v : V) (states : Fin (xs.length + 1) → V)
    (hu : states 0 = u) (hv : states (Fin.last xs.length) = v)
    (hstep : ∀ i : Fin xs.length,
      (states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] →
        states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ∈ insert xs[i.1] (adj xs[i.1])) ∧
      (states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ xs[i.1] →
        states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = states ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) :
    ∃ p : UpdatePath adj u xs v,
      p.weight = (Finset.univ.filter fun i : Fin xs.length ↦
        states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] ∧
        states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = xs[i.1]).card := by
  induction xs generalizing u with
  | nil =>
    have huv : u = v := hu.symm.trans hv
    subst huv
    exact ⟨UpdatePath.nil, by simp⟩
  | cons x xs ih =>
    let states' : Fin (xs.length + 1) → V := fun j ↦ states j.succ
    have hv' : states' (Fin.last xs.length) = v := hv
    have hstep' : ∀ i : Fin xs.length,
        (states' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] →
          states' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ∈ insert xs[i.1] (adj xs[i.1])) ∧
        (states' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ xs[i.1] →
          states' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = states' ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
      fun i ↦ hstep i.succ
    have hcard := card_filter_fin_succ (n := xs.length) fun i : Fin (x :: xs).length ↦
      states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = (x :: xs)[i.1] ∧
      states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = (x :: xs)[i.1]
    have htail : (Finset.univ.filter fun i : Fin xs.length ↦
        states ⟨i.succ.1, Nat.lt_succ_of_lt i.succ.2⟩ = (x :: xs)[i.succ.1] ∧
        states ⟨i.succ.1 + 1, Nat.succ_lt_succ i.succ.2⟩ = (x :: xs)[i.succ.1]).card =
        (Finset.univ.filter fun i : Fin xs.length ↦
          states' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] ∧
          states' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = xs[i.1]).card := by
      congr 1
    have h0 := hstep ⟨0, Nat.zero_lt_succ _⟩
    simp only [List.getElem_cons_zero] at h0
    by_cases hux : u = x
    · subst hux
      rcases Finset.mem_insert.mp (h0.1 hu) with heq | hadj
      · obtain ⟨rest, hrest⟩ := ih u states' heq hv' hstep'
        refine ⟨UpdatePath.pass rest, ?_⟩
        rw [UpdatePath.weight_pass, hrest, hcard, htail]
        rw [ite_eq_left (by dsimp; exact ⟨hu, heq⟩)]; omega
      · obtain ⟨rest, hrest⟩ := ih (states ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ xs.length)⟩)
          states' rfl hv' hstep'
        refine ⟨UpdatePath.jump hadj rest, ?_⟩
        rw [UpdatePath.weight_jump, hrest, hcard, htail]
        rw [ite_eq_right (by
          dsimp
          rintro ⟨_, hnext⟩
          have hnext' : states ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ xs.length)⟩ = u := hnext
          exact hirr u (hnext' ▸ hadj))]; omega
    · have hne0 : states ⟨0, Nat.zero_lt_succ _⟩ ≠ x := fun h ↦ hux (hu.symm.trans h)
      have heq : states' 0 = u := (h0.2 hne0).trans hu
      obtain ⟨rest, hrest⟩ := ih u states' heq hv' hstep'
      refine ⟨UpdatePath.idle hux rest, ?_⟩
      rw [UpdatePath.weight_idle, hrest, hcard, htail]
      rw [ite_eq_right (by dsimp; rintro ⟨hprev, _⟩; exact hux (hu.symm.trans hprev))]; omega

/-- State array induced by an `UpdatePath adj u xs v`. -/
private def UpdatePath.states {adj : V → Finset V} :
    {u : V} → {xs : List V} → {v : V} → UpdatePath adj u xs v → Fin (xs.length + 1) → V
  | u, _, _, .nil => fun _ ↦ u
  | x, _, _, .pass rest => Fin.cons x rest.states
  | u, _, _, .idle _ rest => Fin.cons u rest.states
  | x, _, _, .jump _ rest => Fin.cons x rest.states

private theorem fin_cons_succ_mk {n : ℕ} (a : V) (s : Fin (n + 1) → V) {k : ℕ}
    (hk : k + 1 < n + 2) :
    Fin.cons (α := fun _ ↦ V) a s ⟨k + 1, hk⟩ = s ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl

private theorem fin_cons_last {n : ℕ} (a : V) (s : Fin (n + 1) → V) :
    Fin.cons (α := fun _ ↦ V) a s (Fin.last (n + 1)) = s (Fin.last n) := by
  rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ]

/-- Endpoint, transition, and weight invariants of `UpdatePath.states`. -/
private theorem UpdatePath.states_spec [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v) :
    p.states 0 = u ∧ p.states (Fin.last xs.length) = v ∧
    (∀ i : Fin xs.length,
      (p.states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] →
        p.states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ∈ insert xs[i.1] (adj xs[i.1])) ∧
      (p.states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ xs[i.1] →
        p.states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = p.states ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) ∧
    ((Finset.univ.filter fun i : Fin xs.length ↦
      p.states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = xs[i.1] ∧
      p.states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = xs[i.1]).card = p.weight) := by
  induction p with
  | nil => simp [UpdatePath.states]
  | @pass x xs' v' rest ih =>
    rcases ih with ⟨hz, hl, hst, hwt⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, UpdatePath.states, fin_cons_last]; exact hl
    · intro i
      cases i using Fin.cases with
      | zero => simp [UpdatePath.states, hz]
      | succ j =>
        simpa only [UpdatePath.states, Fin.val_succ, fin_cons_succ_mk, List.getElem_cons_succ]
          using hst j
    · rw [card_filter_fin_succ]
      rw [ite_eq_left (by dsimp [UpdatePath.states]; exact ⟨rfl, hz⟩)]
      have htail : (Finset.univ.filter fun i : Fin xs'.length ↦
          (UpdatePath.pass rest).states ⟨i.succ.1, Nat.lt_succ_of_lt i.succ.2⟩ =
            (x :: xs')[i.succ.1] ∧
          (UpdatePath.pass rest).states ⟨i.succ.1 + 1, Nat.succ_lt_succ i.succ.2⟩ =
            (x :: xs')[i.succ.1]).card = rest.weight := by
        rw [← hwt]; congr 1
      rw [htail, UpdatePath.weight_pass]; omega
  | @idle u' x hux xs' v' rest ih =>
    rcases ih with ⟨hz, hl, hst, hwt⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, UpdatePath.states, fin_cons_last]; exact hl
    · intro i
      cases i using Fin.cases with
      | zero => simp [UpdatePath.states, hz, hux]
      | succ j =>
        simpa only [UpdatePath.states, Fin.val_succ, fin_cons_succ_mk, List.getElem_cons_succ]
          using hst j
    · rw [card_filter_fin_succ]
      rw [ite_eq_right (by dsimp [UpdatePath.states]; rintro ⟨h0, _⟩; exact hux h0)]
      have htail : (Finset.univ.filter fun i : Fin xs'.length ↦
          (UpdatePath.idle hux rest).states ⟨i.succ.1, Nat.lt_succ_of_lt i.succ.2⟩ =
            (x :: xs')[i.succ.1] ∧
          (UpdatePath.idle hux rest).states ⟨i.succ.1 + 1, Nat.succ_lt_succ i.succ.2⟩ =
            (x :: xs')[i.succ.1]).card = rest.weight := by
        rw [← hwt]; congr 1
      rw [htail, UpdatePath.weight_idle]; omega
  | @jump x y hy xs' v' rest ih =>
    rcases ih with ⟨hz, hl, hst, hwt⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, UpdatePath.states, fin_cons_last]; exact hl
    · intro i
      cases i using Fin.cases with
      | zero => simp [UpdatePath.states, hz, hy]
      | succ j =>
        simpa only [UpdatePath.states, Fin.val_succ, fin_cons_succ_mk, List.getElem_cons_succ]
          using hst j
    · rw [card_filter_fin_succ]
      rw [ite_eq_right (by
        dsimp [UpdatePath.states]
        rintro ⟨_, h1⟩
        have h1' : y = x := by rw [← hz]; exact h1
        exact hirr x (h1' ▸ hy))]
      have htail : (Finset.univ.filter fun i : Fin xs'.length ↦
          (UpdatePath.jump hy rest).states ⟨i.succ.1, Nat.lt_succ_of_lt i.succ.2⟩ =
            (x :: xs')[i.succ.1] ∧
          (UpdatePath.jump hy rest).states ⟨i.succ.1 + 1, Nat.succ_lt_succ i.succ.2⟩ =
            (x :: xs')[i.succ.1]).card = rest.weight := by
        rw [← hwt]; congr 1
      rw [htail, UpdatePath.weight_jump]; omega

/-- Count of ring times in `rings` at or before `r`. -/
private noncomputable def ringCountLe {V : Type*} (rings : List (ℝ × V)) (r : ℝ) : ℕ :=
  rings.countP fun q ↦ decide (q.1 ≤ r)

/-- Evaluation of `ringCountLe` on the initial interval before `rings[0].1`. -/
private theorem ringCountLe_eq_zero {rings : List (ℝ × V)}
    (hpws : (rings.map Prod.fst).Pairwise (· < ·)) {r : ℝ}
    (hr : ∀ h0 : 0 < rings.length, r < rings[0].1) : ringCountLe rings r = 0 := by
  rw [ringCountLe, List.countP_eq_zero]
  intro q hq
  simp only [decide_eq_true_eq, not_le]
  obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
  cases k with
  | zero => rw [← hqk]; exact hr (List.length_pos_of_mem hq)
  | succ k' =>
    have hp := List.pairwise_iff_getElem.mp hpws 0 (k' + 1) (by simpa using Nat.pos_of_ne_zero (by
      intro h; simp [h] at hk)) (by simpa using hk) (Nat.zero_lt_succ k')
    simp only [List.getElem_map] at hp
    rw [← hqk]
    exact (hr (Nat.zero_lt_of_lt hk)).trans hp

/-- Evaluation of `ringCountLe` between `rings[i].1` and `rings[i + 1].1`. -/
private theorem ringCountLe_eq_succ {rings : List (ℝ × V)}
    (hpws : (rings.map Prod.fst).Pairwise (· < ·)) (i : Fin rings.length) {r : ℝ}
    (hlo : rings[i.1].1 ≤ r) (hhi : ∀ hnext : i.1 + 1 < rings.length, r < rings[i.1 + 1].1) :
    ringCountLe rings r = i.1 + 1 := by
  have heq : rings = rings.take (i.1 + 1) ++ rings.drop (i.1 + 1) :=
    (List.take_append_drop (i.1 + 1) rings).symm
  rw [ringCountLe]
  nth_rw 1 [heq]
  rw [List.countP_append]
  have h1 : (rings.take (i.1 + 1)).countP (fun q ↦ decide (q.1 ≤ r)) = i.1 + 1 := by
    rw [List.countP_eq_length.mpr, List.length_take, Nat.min_eq_left i.2]
    intro q hq
    simp only [decide_eq_true_eq]
    obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_take, Nat.min_eq_left i.2] at hk
    rw [← hqk, List.getElem_take]
    by_cases hki : k = i.1
    · subst hki; exact hlo
    · have hklt : k < i.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki
      have hp := List.pairwise_iff_getElem.mp hpws k i.1 (by simpa using hk.trans_le i.2)
        (by simp [i.2]) hklt
      simp only [List.getElem_map] at hp
      exact hp.le.trans hlo
  have h2 : (rings.drop (i.1 + 1)).countP (fun q ↦ decide (q.1 ≤ r)) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq
    simp only [decide_eq_true_eq, not_le]
    obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_drop] at hk
    have hlt : i.1 + 1 < rings.length := by omega
    rw [← hqk, List.getElem_drop]
    by_cases hk0 : k = 0
    · subst hk0; exact hhi hlt
    · have hp := List.pairwise_iff_getElem.mp hpws (i.1 + 1) (i.1 + 1 + k)
        (by simpa using hlt) (by simpa using (by omega : i.1 + 1 + k < rings.length))
        (by omega)
      simp only [List.getElem_map] at hp
      exact (hhi hlt).trans hp
  rw [h1, h2, add_zero]

/-- Continuous-time `LatticePath` existence matching any `UpdatePath adj u (rings.map Prod.snd) v`
with identical weight when `ValidRingTimes t rings` and `0 ≤ t`. -/
private theorem exists_latticePath_of_updatePath [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) {rings : List (ℝ × V)} {t : ℝ} (_ht : 0 ≤ t)
    (hrings : ValidRingTimes t rings) {u v : V}
    (p : UpdatePath adj u (rings.map Prod.snd) v) :
    ∃ γ : LatticePath adj rings t u v, γ.weight = p.weight := by
  let states' : Fin (rings.length + 1) → V := fun j ↦ p.states ⟨j.1, by simp [j.2]⟩
  obtain ⟨hz, hl, hst, hwt⟩ := p.states_spec hirr
  have hlt_len : ∀ r : ℝ, ringCountLe rings r < rings.length + 1 := fun r ↦
    Nat.lt_succ_of_le (List.countP_le_length)
  have h0_eq : ringCountLe rings 0 = 0 :=
    ringCountLe_eq_zero hrings.2 fun h0 ↦ (hrings.1 _ (List.getElem_mem h0)).1
  have ht_eq : ringCountLe rings t = rings.length := by
    rw [ringCountLe, List.countP_eq_length.mpr]
    intro q hq
    simp only [decide_eq_true_eq]
    exact (hrings.1 q hq).2
  have hl' : p.states ⟨rings.length, by simp⟩ = v := by
    convert hl; simp [Fin.last]
  refine ⟨{
    toFun := fun r ↦ states' ⟨ringCountLe rings r, hlt_len r⟩
    start_eq := by simpa [states', h0_eq] using hz
    end_eq := by simpa [states', ht_eq] using hl'
    states := states'
    states_zero := by simpa [states'] using hz
    states_last := by simpa [states', Fin.last] using hl'
    step_valid := fun i ↦ by simpa [states'] using hst ⟨i.1, by simp⟩
    piecewise_const_init := fun r _ hr ↦ by
      simp only [ringCountLe_eq_zero hrings.2 hr]; rfl
    piecewise_const_mid := fun i r hlo hhi ↦ by
      simp only [ringCountLe_eq_succ hrings.2 i hlo hhi]
  }, ?_⟩
  rw [← hwt]
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, by simp⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.1, by simpa only [List.length_map] using i.2⟩, ?_, Fin.ext rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hi ⊢
    exact hi

/-- **Continuous-Time LPP Characterization (`eq:LPP_characterization`)**: for sorted positive
ring times `rings` in `(0, t]`, `applyUpdates adj (rings.map Prod.snd) (seedProfile u) v` equals
the supremum of `(γ.weight : WithBot ℕ)` over all continuous-time piecewise-constant paths
`γ : LatticePath adj rings t u v`. -/
theorem applyUpdates_seedProfile_eq_sSup_latticePath [DecidableEq V] {adj : V → Finset V}
    (hirr : ∀ x, x ∉ adj x) {rings : List (ℝ × V)} {t : ℝ} (ht : 0 ≤ t)
    (hrings : ValidRingTimes t rings) (u v : V) :
    applyUpdates adj (rings.map Prod.snd) (seedProfile (α := ℕ) u) v =
      sSup (Set.range fun γ : LatticePath adj rings t u v ↦ (γ.weight : WithBot ℕ)) := by
  rw [applyUpdates_seedProfile_eq_sSup hirr]
  by_cases hempty : IsEmpty (UpdatePath adj u (rings.map Prod.snd) v)
  · have hle : IsEmpty (LatticePath adj rings t u v) := ⟨fun γ ↦ by
      obtain ⟨p, _⟩ := exists_updatePath_of_states hirr (rings.map Prod.snd) u v
        (fun j ↦ γ.states ⟨j.1, by simpa only [List.length_map] using j.2⟩) γ.states_zero
        (by convert γ.states_last using 2; simp [Fin.last])
        (fun i ↦ by simpa using γ.step_valid ⟨i.1, by simpa using i.2⟩)
      exact hempty.false p⟩
    simp [Set.range_eq_empty]
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hempty
    obtain ⟨γ₀, _⟩ := exists_latticePath_of_updatePath hirr ht hrings p₀
    have hbddP : BddAbove
        (Set.range fun p : UpdatePath adj u (rings.map Prod.snd) v ↦ (p.weight : WithBot ℕ)) :=
      ⟨((rings.map Prod.snd).length : WithBot ℕ), by
        rintro _ ⟨p, rfl⟩
        exact Nat.cast_le.mpr p.weight_le_length⟩
    have hbddG : BddAbove
        (Set.range fun γ : LatticePath adj rings t u v ↦ (γ.weight : WithBot ℕ)) :=
      ⟨(rings.length : WithBot ℕ), by
        rintro _ ⟨γ, rfl⟩
        exact Nat.cast_le.mpr γ.weight_le_length⟩
    apply le_antisymm
    · refine csSup_le ⟨_, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      obtain ⟨γ, hγ⟩ := exists_latticePath_of_updatePath hirr ht hrings p
      exact le_csSup hbddG ⟨γ, congrArg Nat.cast hγ⟩
    · refine csSup_le ⟨_, γ₀, rfl⟩ ?_
      rintro _ ⟨γ, rfl⟩
      obtain ⟨p, hp⟩ := exists_updatePath_of_states hirr (rings.map Prod.snd) u v
        (fun j ↦ γ.states ⟨j.1, by simpa only [List.length_map] using j.2⟩) γ.states_zero
        (by convert γ.states_last using 2; simp [Fin.last])
        (fun i ↦ by simpa using γ.step_valid ⟨i.1, by simpa using i.2⟩)
      have hwt : p.weight = γ.weight := by
        rw [hp]
        refine Finset.card_bij (fun i _ ↦ ⟨i.1, by simpa only [List.length_map] using i.2⟩)
          (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ ⟨⟨i.1, by simpa only [List.length_map] using i.2⟩, ?_, Fin.ext rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hi ⊢
          exact hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hi ⊢
          exact hi
      exact le_csSup hbddP ⟨p, congrArg Nat.cast hwt⟩

end ContinuousLPP

end Papers.arxiv_2609_24056
