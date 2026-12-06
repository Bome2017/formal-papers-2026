module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18646.Subgraphs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eulerian-to-Sequence Bridge, Simple Period Bounds, and Lempel Lift

This module formalizes the sequence-extraction bridge from Eulerian de Bruijn subdigraphs to window,
negative orientable, and orientable sequences, the elementary upper bounds on `\ell(n, k)` and
`\lambda(n, k)`, and the structural and connectivity lifting properties of the Lempel homomorphism
`D` from Section 5 of Chris J. Mitchell and Peter R. Wild, *"Constructing orientable and negative
orientable sequences with asymptotically optimal period"* (`arXiv:2603.18646v2`), under standard
Lean axioms.

## Main declarations

- `IsWindowSequence.injective_seqWindow`, `IsWindowSequence.seqMinimalPeriod_le_pow`,
  `bddAbove_nosPeriods`, `bddAbove_osPeriods`: window injectivity and `k ^ n` period bounds.
- `exists_windowSequence_of_isEulerianDigraph`, `exists_nos_of_isEulerianDigraph`,
  `exists_os_of_isEulerianDigraph`: sequence extraction from closed Eulerian trails.
- `maxNOSPeriod_le_simple_bound`, `card_symmetricTuples`, `maxOSPeriod_le_simple_bound`:
  simple upper bounds on `\ell(n, k)` and `\lambda(n, k)`.
- `lempelVertex`, `edgeSource_lempelD`, `edgeTarget_lempelD`, `lempelD_tupleReverse`,
  `lempelLiftTuple`, `lempelPreimageEquiv`, `ncard_preimage_lempelD`,
  `isAntisymmetricSet_preimage_lempelD`, `outDegree_subdigraphOfEdges_preimage_lempelD`,
  `inDegree_subdigraphOfEdges_preimage_lempelD`, `isBalanced_subdigraphOfEdges_preimage_lempelD`,
  `lempelPreimage_antisymmetric_and_degrees`: Lempel preimage properties.
- `exists_reflTransGen_subdigraphOfEdges_preimage_lempelD`, `lempelBaseVertex`,
  `active_reachable_lempelPreimage_lowerPseudoweightEdges`,
  `isEulerianDigraph_lempelPreimage_of_superset_lower`,
  `exists_os_lempelPreimage_of_superset_lower`: path lifting and connectivity of `D^{-1}`.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex`
(`arXiv:2603.18646v2`):
- Lines 1259–1265, 1391–1394 — `exists_windowSequence_of_isEulerianDigraph`,
  `exists_nos_of_isEulerianDigraph`, `exists_os_of_isEulerianDigraph`.
- Lines 1277–1287 (Lemma 5.1) — `maxNOSPeriod_le_simple_bound`.
- Lines 1356–1362 (Lemma 5.3) —
  `lempelPreimage_antisymmetric_and_degrees`.
- Lines 1374–1389 (Lemma 5.5) —
  `active_reachable_lempelPreimage_lowerPseudoweightEdges`,
  `isEulerianDigraph_lempelPreimage_of_superset_lower`.
- Lines 1440–1449 (Lemma 5.7) — `card_symmetricTuples`,
  `maxOSPeriod_le_simple_bound`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4.4 and 5.2).
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function Relation

/-! ### Window injectivity and period boundedness -/

section WindowBounds

/-- Over one minimal period `m = Dynamics.seqMinimalPeriod S`, the `n`-windows of a window sequence
`S` are pairwise distinct. -/
theorem IsWindowSequence.injective_seqWindow {k n : ℕ} {S : ℕ → ZMod k}
    (hS : IsWindowSequence k n S) :
    Injective (fun i : Fin (Dynamics.seqMinimalPeriod S) ↦ seqWindow n S i.1) := by
  obtain ⟨_, _, _, hmod⟩ := isWindowSequence_iff.mp hS
  intro i j hij; have h := hmod i.1 j.1 hij
  rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h; exact Fin.ext h

/-- Every `k`-ary `n`-window sequence has minimal period at most `k ^ n`. -/
theorem IsWindowSequence.seqMinimalPeriod_le_pow {k n : ℕ} {S : ℕ → ZMod k}
    (hS : IsWindowSequence k n S) : Dynamics.seqMinimalPeriod S ≤ k ^ n := by
  obtain ⟨hk, _, _, _⟩ := isWindowSequence_iff.mp hS
  have : NeZero k := ⟨by omega⟩
  simpa [Fintype.card_fin, Fintype.card_fun, ZMod.card] using
    Fintype.card_le_of_injective _ hS.injective_seqWindow

/-- The set of minimal periods of `k`-ary negative orientable sequences of order `n` is bounded
above by `k ^ n`. -/
theorem bddAbove_nosPeriods (n k : ℕ) :
    BddAbove {m : ℕ | ∃ S : ℕ → ZMod k,
      IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m} := by
  exact ⟨k ^ n, fun _ ⟨_, hNOS, hper⟩ ↦
    hper ▸ (isNegativeOrientableSequence_iff.mp hNOS).1.seqMinimalPeriod_le_pow⟩

/-- The set of minimal periods of `k`-ary orientable sequences of order `n` is bounded above by
`k ^ n`. -/
theorem bddAbove_osPeriods (n k : ℕ) :
    BddAbove {m : ℕ | ∃ S : ℕ → ZMod k,
      IsOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m} := by
  exact ⟨k ^ n, fun _ ⟨_, hOS, hper⟩ ↦
    hper ▸ (isOrientableSequence_iff.mp hOS).1.seqMinimalPeriod_le_pow⟩

end WindowBounds

/-! ### Eulerian subdigraph to window / NOS / OS sequence bridge -/

section EulerianSequenceBridge

private lemma arrowWalk_arrows_fst_zero {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) (hpos : 0 < p.arrows.length) :
    (p.arrows[0]'hpos).1 = s := by
  induction p with
  | nil => simp at hpos
  | @cons x y p' e ih =>
    change TauCeti.ArrowWalk Q s x at p'; change Q x y at e
    by_cases hlen : p'.arrows.length = 0
    · have hp_nil : p'.arrows = [] := List.length_eq_zero_iff.mp hlen
      have hsx : s = x :=
        @Quiver.Path.eq_of_length_zero V ⟨Q⟩ s x p' (TauCeti.ArrowWalk.arrows_eq_nil_iff.mp hp_nil)
      subst hsx; simp [TauCeti.ArrowWalk.arrows_cons, hp_nil]
    · have hpos' : 0 < p'.arrows.length := Nat.pos_of_ne_zero hlen
      have hget : ((p'.cons e).arrows[0]'hpos) = (p'.arrows[0]'hpos') := by
        simp only [TauCeti.ArrowWalk.arrows_cons]; exact List.getElem_append_left hpos'
      rw [hget]; exact ih hpos'

private lemma arrowWalk_arrows_snd_last {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) (hpos : 0 < p.arrows.length) :
    (p.arrows[p.arrows.length - 1]'(by omega)).2.1 = t := by
  induction p with
  | nil => simp at hpos
  | @cons x y p' e _ =>
    change TauCeti.ArrowWalk Q s x at p'; change Q x y at e
    have hget : ((p'.cons e).arrows[(p'.cons e).arrows.length - 1]'(by simp)) = ⟨x, y, e⟩ := by
      simp only [TauCeti.ArrowWalk.arrows_cons]; rw [List.getElem_append_right (by simp)]; simp
    rw [hget]

private lemma arrowWalk_arrows_snd_eq_fst_succ {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) {r : ℕ} (hr : r + 1 < p.arrows.length) :
    (p.arrows[r]'(by omega)).2.1 = (p.arrows[r + 1]'hr).1 := by
  induction p with
  | nil => simp at hr
  | @cons x y p' e ih =>
    change TauCeti.ArrowWalk Q s x at p'; change Q x y at e
    have hlen : (p'.cons e).arrows.length = p'.arrows.length + 1 := by simp
    have hr_lt : r + 1 < p'.arrows.length + 1 := hlen ▸ hr
    by_cases hr' : r + 1 < p'.arrows.length
    · have h1 : ((p'.cons e).arrows[r]'(by omega)) = (p'.arrows[r]'(by omega)) := by
        simp only [TauCeti.ArrowWalk.arrows_cons]; exact List.getElem_append_left (by omega)
      have h2 : ((p'.cons e).arrows[r + 1]'hr) = (p'.arrows[r + 1]'hr') := by
        simp only [TauCeti.ArrowWalk.arrows_cons]; exact List.getElem_append_left hr'
      rw [h1, h2]; exact ih hr'
    · have hreq : r + 1 = p'.arrows.length := by omega
      have hpos' : 0 < p'.arrows.length := by omega
      have h1 : ((p'.cons e).arrows[r]'(by omega)) =
          (p'.arrows[p'.arrows.length - 1]'(by omega)) := by
        simp only [TauCeti.ArrowWalk.arrows_cons]
        rw [List.getElem_append_left (by omega)]; congr 1; omega
      have h2 : ((p'.cons e).arrows[r + 1]'hr) = ⟨x, y, e⟩ := by
        simp only [TauCeti.ArrowWalk.arrows_cons]
        rw [List.getElem_append_right (by omega)]; simp [hreq]
      rw [h1, h2, arrowWalk_arrows_snd_last p' hpos']

private lemma closed_arrowWalk_snd_mod_eq_fst_succ_mod {V : Type*} {Q : V → V → Type*} {v₀ : V}
    (p : TauCeti.ArrowWalk Q v₀ v₀) (hpos : 0 < p.arrows.length) (i : ℕ) :
    (p.arrows[i % p.arrows.length]'(Nat.mod_lt i hpos)).2.1 =
      (p.arrows[(i + 1) % p.arrows.length]'(Nat.mod_lt _ hpos)).1 := by
  let M := p.arrows.length; have hlt : i % M < M := Nat.mod_lt i hpos
  by_cases hstep : i % M + 1 < M
  · have hmod_eq : (i + 1) % M = i % M + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hstep]
    have hget : (p.arrows[(i + 1) % M]'(Nat.mod_lt _ hpos)) = (p.arrows[i % M + 1]'hstep) := by
      congr 1
    rw [hget]; exact arrowWalk_arrows_snd_eq_fst_succ p hstep
  · have hlast : i % M = M - 1 := by omega
    have hmod_zero : (i + 1) % M = 0 := by
      rw [← Nat.mod_add_mod, show i % M + 1 = M by omega, Nat.mod_self]
    have hget1 : (p.arrows[i % M]'hlt) = (p.arrows[M - 1]'(by omega)) := by congr 1
    have hget2 : (p.arrows[(i + 1) % M]'(Nat.mod_lt _ hpos)) = (p.arrows[0]'hpos) := by congr 1
    rw [hget1, hget2, arrowWalk_arrows_snd_last p hpos, arrowWalk_arrows_fst_zero p hpos]

private noncomputable def arrowEdge {α : Type*} {n : ℕ} {E : Set (Fin n → α)}
    (e : Σ x y, (subdigraphOfEdges E).AdjHom x y) : Fin n → α :=
  ((subdigraphOfEdges_adj E e.1 e.2.1).mp e.2.2.down).choose

private lemma arrowEdge_spec {α : Type*} {n : ℕ} {E : Set (Fin n → α)}
    (e : Σ x y, (subdigraphOfEdges E).AdjHom x y) :
    arrowEdge e ∈ E ∧ edgeSource (arrowEdge e) = e.1 ∧ edgeTarget (arrowEdge e) = e.2.1 :=
  ((subdigraphOfEdges_adj E e.1 e.2.1).mp e.2.2.down).choose_spec

private lemma arrowEdge_injective {α : Type*} {n : ℕ} {E : Set (Fin n → α)} :
    Injective (arrowEdge (E := E)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  have hx : x₁ = x₂ :=
    (arrowEdge_spec ⟨x₁, y₁, e₁⟩).2.1.symm.trans (h ▸ (arrowEdge_spec ⟨x₂, y₂, e₂⟩).2.1)
  have hy : y₁ = y₂ :=
    (arrowEdge_spec ⟨x₁, y₁, e₁⟩).2.2.symm.trans (h ▸ (arrowEdge_spec ⟨x₂, y₂, e₂⟩).2.2)
  subst hx; subst hy; simp [Subsingleton.elim e₁ e₂]

/-- Any nonempty Eulerian subdigraph `subdigraphOfEdges E` of `B_k(n - 1)` (`k ≥ 2`, `n ≥ 2`)
yields a periodic `k`-ary `n`-window sequence `S` of minimal period `E.ncard` whose set of
`n`-windows is `E`. -/
theorem exists_windowSequence_of_isEulerianDigraph {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    {E : Set (Fin n → ZMod k)} (hE_ne : E.Nonempty)
    (hE_eul : IsEulerianDigraph (subdigraphOfEdges E)) :
    ∃ S : ℕ → ZMod k, IsWindowSequence k n S ∧
      Dynamics.seqMinimalPeriod S = E.ncard ∧ Set.range (seqWindow n S) = E := by
  obtain ⟨_, v₀, p, hp⟩ := isEulerianDigraph_iff.mp hE_eul
  let M := p.arrows.length
  have hM_card : M = E.ncard := by
    dsimp only [M]
    rw [TauCeti.ArrowWalk.length_arrows, hp.length_eq_arcCount, arcCount_subdigraphOfEdges hn E]
  have hM_pos : 0 < M := hM_card.symm ▸ (Set.ncard_pos (Set.toFinite E)).mpr hE_ne
  let w : Fin M → (Fin n → ZMod k) := fun r ↦ arrowEdge (p.arrows[r.1]'r.2)
  have hw_mem : ∀ r : Fin M, w r ∈ E := fun r ↦ (arrowEdge_spec _).1
  have hw_inj : Injective w := fun _ _ hr ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hp.nodup_arrows).mp (arrowEdge_injective hr))
  have hw_surj : ∀ b ∈ E, ∃ r : Fin M, w r = b := fun b hb ↦ by
    let e : Σ x y, (subdigraphOfEdges E).AdjHom x y :=
      ⟨edgeSource b, edgeTarget b, ⟨(subdigraphOfEdges_adj E _ _).mpr ⟨b, hb, rfl, rfl⟩⟩⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hp.mem_arrows e)
    have hspec := arrowEdge_spec (p.arrows[idx]'hidx)
    have hs := hspec.2.1.trans (congrArg Sigma.fst hget)
    have ht := hspec.2.2.trans (congrArg (fun a ↦ a.2.1) hget)
    exact ⟨⟨idx, hidx⟩, edgeSourceTarget_injective hn (Prod.ext hs ht)⟩
  have hlink : ∀ i : ℕ, edgeTarget (w ⟨i % M, Nat.mod_lt i hM_pos⟩) =
      edgeSource (w ⟨(i + 1) % M, Nat.mod_lt _ hM_pos⟩) := fun i ↦ by
    rw [(arrowEdge_spec (p.arrows[i % M]'(Nat.mod_lt i hM_pos))).2.2,
      (arrowEdge_spec (p.arrows[(i + 1) % M]'(Nat.mod_lt _ hM_pos))).2.1]
    exact closed_arrowWalk_snd_mod_eq_fst_succ_mod p hM_pos i
  let S : ℕ → ZMod k := fun i ↦ w ⟨i % M, Nat.mod_lt i hM_pos⟩ ⟨0, by omega⟩
  have hS_step : ∀ m : ℕ, ∀ hm : m < n, ∀ i : ℕ,
      S (i + m) = w ⟨i % M, Nat.mod_lt i hM_pos⟩ ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _ _; simp [S]
    | succ m ih =>
      intro hm1 i; rw [show i + (m + 1) = (i + 1) + m by omega, ih (by omega) (i + 1)]
      have hcoord := congrFun (congrArg (DeBruijnVertex.equivTuple (ZMod k) (n - 1))
        (hlink i)) ⟨m, by omega⟩
      rw [equivTuple_edgeTarget, equivTuple_edgeSource] at hcoord; exact hcoord.symm
  have hwin : ∀ i : ℕ, seqWindow n S i = w ⟨i % M, Nat.mod_lt i hM_pos⟩ := fun i ↦ by
    ext j; rw [seqWindow_apply, hS_step j.1 j.2 i]
  have hper_M : Periodic S M := fun i ↦ by dsimp only [S]; simp [Nat.add_mod_right]
  have hwin_inj_mod : ∀ i j : ℕ, seqWindow n S i = seqWindow n S j → i ≡ j [MOD M] :=
    fun i j hij ↦ congrArg Fin.val (hw_inj ((hwin i).symm.trans (hij.trans (hwin j))))
  have hleast : Dynamics.HasLeastPeriod S M := by
    rw [Dynamics.hasLeastPeriod_iff]; refine ⟨hM_pos, hper_M, fun d hd hper_d ↦ ?_⟩
    have hwin_d : seqWindow n S d = seqWindow n S 0 := by
      ext j; rw [seqWindow_apply, seqWindow_apply, zero_add, add_comm, hper_d j.1]
    have hmod_d := hwin_inj_mod d 0 hwin_d; rw [Nat.ModEq, Nat.zero_mod] at hmod_d
    exact Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero hmod_d)
  have hmin_eq : Dynamics.seqMinimalPeriod S = M :=
    (Dynamics.hasLeastPeriod_iff_minimalPeriod_eq hM_pos).mp hleast
  refine ⟨S, isWindowSequence_iff.mpr ⟨by omega, by omega, ⟨M, hM_pos, hper_M⟩,
    fun i j hij ↦ hmin_eq ▸ hwin_inj_mod i j hij⟩, hmin_eq.trans hM_card, ?_⟩
  ext b; simp only [Set.mem_range]; refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨i, rfl⟩; rw [hwin i]; exact hw_mem _
  · obtain ⟨r, rfl⟩ := hw_surj b hb
    exact ⟨r.1, (hwin r.1).trans (congrArg w (Fin.ext (Nat.mod_eq_of_lt r.2)))⟩

/-- Any nonempty antinegasymmetric Eulerian subdigraph `subdigraphOfEdges E` (`k ≥ 2`, `n ≥ 2`)
yields a negative orientable sequence of minimal period `E.ncard`, so
`E.ncard ≤ maxNOSPeriod n k`. -/
theorem exists_nos_of_isEulerianDigraph {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    {E : Set (Fin n → ZMod k)} (hE_ne : E.Nonempty)
    (hE_eul : IsEulerianDigraph (subdigraphOfEdges E)) (hE_anti : IsAntinegasymmetricSet E) :
    (∃ S : ℕ → ZMod k,
        IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = E.ncard) ∧
      E.ncard ≤ maxNOSPeriod n k := by
  obtain ⟨S, hwin, hper, hrange⟩ := exists_windowSequence_of_isEulerianDigraph hk hn hE_ne hE_eul
  have hNOS : IsNegativeOrientableSequence k n S := isNegativeOrientableSequence_iff.mpr
    ⟨hwin, fun i j ↦ isAntinegasymmetricSet_iff.mp hE_anti _
      (hrange ▸ Set.mem_range_self i) _ (hrange ▸ Set.mem_range_self j)⟩
  exact ⟨⟨S, hNOS, hper⟩, maxNOSPeriod_def n k ▸ le_csSup (bddAbove_nosPeriods n k) ⟨S, hNOS, hper⟩⟩

/-- Any nonempty antisymmetric Eulerian subdigraph `subdigraphOfEdges E` (`k ≥ 2`, `n ≥ 2`) yields
an orientable sequence of minimal period `E.ncard`, so `E.ncard ≤ maxOSPeriod n k`. -/
theorem exists_os_of_isEulerianDigraph {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    {E : Set (Fin n → ZMod k)} (hE_ne : E.Nonempty)
    (hE_eul : IsEulerianDigraph (subdigraphOfEdges E)) (hE_anti : IsAntisymmetricSet E) :
    (∃ S : ℕ → ZMod k,
        IsOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = E.ncard) ∧
      E.ncard ≤ maxOSPeriod n k := by
  obtain ⟨S, hwin, hper, hrange⟩ := exists_windowSequence_of_isEulerianDigraph hk hn hE_ne hE_eul
  have hOS : IsOrientableSequence k n S := isOrientableSequence_iff.mpr
    ⟨hwin, fun i j ↦ isAntisymmetricSet_iff.mp hE_anti _
      (hrange ▸ Set.mem_range_self i) _ (hrange ▸ Set.mem_range_self j)⟩
  exact ⟨⟨S, hOS, hper⟩, maxOSPeriod_def n k ▸ le_csSup (bddAbove_osPeriods n k) ⟨S, hOS, hper⟩⟩

end EulerianSequenceBridge

/-! ### Simple upper bounds on `\ell(n, k)` and `\lambda(n, k)` -/

section SimpleUpperBounds

private lemma two_mul_period_add_fixed_le_pow {k n : ℕ} [NeZero k] {S : ℕ → ZMod k}
    (hwin : IsWindowSequence k n S) {f : (Fin n → ZMod k) → (Fin n → ZMod k)}
    (hinv : Involutive f) (hno : ∀ i j : ℕ, seqWindow n S i ≠ f (seqWindow n S j)) :
    2 * Dynamics.seqMinimalPeriod S + {a : Fin n → ZMod k | a = f a}.ncard ≤ k ^ n := by
  let m' := Dynamics.seqMinimalPeriod S
  let W : Set (Fin n → ZMod k) := (fun i : Fin m' ↦ seqWindow n S i.1) '' Set.univ
  let W' : Set (Fin n → ZMod k) := f '' W
  let Fix : Set (Fin n → ZMod k) := {a : Fin n → ZMod k | a = f a}
  have hW_card : W.ncard = m' := by
    rw [Set.ncard_image_of_injective Set.univ hwin.injective_seqWindow, Set.ncard_univ,
      Nat.card_fin]
  have hW'_card : W'.ncard = m' := by rw [Set.ncard_image_of_injective W hinv.injective, hW_card]
  have hdisj_WW' : Disjoint W W' := by
    rw [Set.disjoint_left]; rintro _ ⟨i, -, rfl⟩ ⟨_, ⟨j, -, rfl⟩, heq⟩; exact hno i.1 j.1 heq.symm
  have hdisj_WF : Disjoint W Fix := by
    rw [Set.disjoint_left]; rintro _ ⟨i, -, rfl⟩ hF; exact hno i.1 i.1 hF
  have hdisj_W'F : Disjoint W' Fix := by
    rw [Set.disjoint_left]; rintro _ ⟨u, huW, rfl⟩ hF
    have h2 := congrArg f (show f u = f (f u) from hF); rw [hinv u] at h2
    exact Set.disjoint_left.mp hdisj_WF huW h2
  have hunion1 : (W ∪ W').ncard = m' + m' := by
    rw [Set.ncard_union_eq hdisj_WW' (Set.toFinite W) (Set.toFinite W'), hW_card, hW'_card]
  have hunion2 : ((W ∪ W') ∪ Fix).ncard = m' + m' + Fix.ncard := by
    rw [Set.ncard_union_eq (Disjoint.union_left hdisj_WF hdisj_W'F)
      (Set.toFinite _) (Set.toFinite Fix), hunion1]
  have hle_univ : ((W ∪ W') ∪ Fix).ncard ≤ (Set.univ : Set (Fin n → ZMod k)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have huniv_card : (Set.univ : Set (Fin n → ZMod k)).ncard = k ^ n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  dsimp only [m', Fix] at hunion2 hle_univ ⊢; omega

/-- Simple upper bound on `\ell(n, k)`: for any `n : ℕ` and
`k ≥ 2`, every negative orientable sequence of order `n` over `ZMod k` has period at most
`(k ^ n - parityFactor k * k ^ ((n - 1) / 2)) / 2` for odd `n` and `(k ^ n - k ^ (n / 2)) / 2` for
even `n`. -/
theorem maxNOSPeriod_le_simple_bound {n k : ℕ} (hk : 2 ≤ k) :
    maxNOSPeriod n k ≤
      if Odd n then (k ^ n - parityFactor k * k ^ ((n - 1) / 2)) / 2
      else (k ^ n - k ^ (n / 2)) / 2 := by
  have : NeZero k := ⟨by omega⟩
  let P : Set ℕ := {m : ℕ | ∃ S : ℕ → ZMod k,
    IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m}
  rw [maxNOSPeriod_def]; change sSup P ≤ _
  rcases P.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  · refine csSup_le hne ?_
    rintro m ⟨S, hNOS, rfl⟩; obtain ⟨hwin, hno⟩ := isNegativeOrientableSequence_iff.mp hNOS
    have hinv : Involutive (fun u : Fin n → ZMod k ↦ -tupleReverse u) := fun u ↦ by
      dsimp only; rw [tupleReverse_neg, neg_neg, tupleReverse_tupleReverse]
    have hsum_le := two_mul_period_add_fixed_le_pow hwin hinv hno
    have hfix_eq : {a : Fin n → ZMod k | a = -tupleReverse a} =
        {a : Fin n → ZMod k | IsNegasymmetricTuple a} := by ext a; simp [isNegasymmetricTuple_iff]
    rw [hfix_eq, card_negasymmetricTuples hk] at hsum_le
    split_ifs with hodd
    · have hdiv_eq : (n - 1) / 2 = n / 2 := by obtain ⟨r, rfl⟩ := hodd; omega
      have hpf : (if Even k ∧ Odd n then 2 else 1) = parityFactor k := by
        by_cases hev : Even k
        · simp [hev, hodd]
        · simp [hev, Nat.not_even_iff_odd.mp hev]
      rw [hpf, ← hdiv_eq] at hsum_le; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hodd h.2).elim, one_mul] at hsum_le; omega

/-- Exact enumeration of symmetric (palindromic) `k`-ary `n`-tuples: `k ^ ((n + 1) / 2)` for odd `n`
and `k ^ (n / 2)` for even `n`. -/
theorem card_symmetricTuples {k n : ℕ} (hk : 1 ≤ k) :
    {a : Fin n → ZMod k | IsSymmetricTuple a}.ncard =
      if Odd n then k ^ ((n + 1) / 2) else k ^ (n / 2) := by
  have : NeZero k := ⟨by omega⟩
  classical
  let d := (n + 1) / 2
  let e : {a : Fin n → ZMod k // IsSymmetricTuple a} ≃ (Fin d → ZMod k) :=
    { toFun := fun ⟨a, _⟩ i ↦ a ⟨i.1, by have := i.2; omega⟩
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i.1 < d then f ⟨i.1, hi⟩
          else f ⟨n - 1 - i.1, by have := i.2; omega⟩, by
          rw [isSymmetricTuple_iff]; ext i; rw [tupleReverse_apply]
          have hi_lt : i.1 < n := i.2; simp only [Fin.val_rev]
          split_ifs with h1 h2
          · exact congrArg f (Fin.ext (by dsimp; omega))
          · exact congrArg f (Fin.ext (by dsimp; omega))
          · exact congrArg f (Fin.ext (by dsimp; omega))
          · omega⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        ext i; have hi_lt : i.1 < n := i.2; dsimp only
        split_ifs with h1
        · rfl
        · have hrev := congrFun (isSymmetricTuple_iff.mp ha) i; rw [tupleReverse_apply] at hrev
          exact (congrArg a (Fin.ext (by simp [Fin.val_rev]; omega))).trans hrev.symm
      right_inv := fun f ↦ funext fun i ↦ by simp [i.2] }
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  change Fintype.card {a : Fin n → ZMod k // IsSymmetricTuple a} = _
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  split_ifs with hodd
  · rfl
  · obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    dsimp only [d]; rw [show (r + r + 1) / 2 = (r + r) / 2 by omega]

/-- Simple upper bound on `\lambda(n, k)`: for any `n : ℕ` and
`k ≥ 2`, every orientable sequence of order `n` over `ZMod k` has period at most
`(k ^ n - k ^ ((n + 1) / 2)) / 2` for odd `n` and `(k ^ n - k ^ (n / 2)) / 2` for even `n`. -/
theorem maxOSPeriod_le_simple_bound {n k : ℕ} (hk : 2 ≤ k) :
    maxOSPeriod n k ≤
      if Odd n then (k ^ n - k ^ ((n + 1) / 2)) / 2
      else (k ^ n - k ^ (n / 2)) / 2 := by
  have : NeZero k := ⟨by omega⟩
  let P : Set ℕ := {m : ℕ | ∃ S : ℕ → ZMod k,
    IsOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m}
  rw [maxOSPeriod_def]; change sSup P ≤ _
  rcases P.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  · refine csSup_le hne ?_
    rintro m ⟨S, hOS, rfl⟩; obtain ⟨hwin, hno⟩ := isOrientableSequence_iff.mp hOS
    have hsum_le := two_mul_period_add_fixed_le_pow hwin tupleReverse_involutive hno
    have hfix_eq : {a : Fin n → ZMod k | a = tupleReverse a} =
        {a : Fin n → ZMod k | IsSymmetricTuple a} := by ext a; simp [isSymmetricTuple_iff]
    rw [hfix_eq, card_symmetricTuples (by omega : 1 ≤ k)] at hsum_le
    split_ifs at hsum_le ⊢ <;> omega

end SimpleUpperBounds

/-! ### Lempel homomorphism lift properties -/

section LempelLiftProperties

/-- Vertex action of the Lempel homomorphism `D`, sending a vertex `u : DeBruijnVertex (ZMod k) n`
to its first-difference vertex in `DeBruijnVertex (ZMod k) (n - 1)`. -/
def lempelVertex {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : DeBruijnVertex (ZMod k) (n - 1) :=
  (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).symm
    (fun i ↦ DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1 + 1, by omega⟩ -
      DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1, by omega⟩)

lemma lempelVertex_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    lempelVertex u = (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).symm
      (fun i ↦ DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1 + 1, by omega⟩ -
        DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1, by omega⟩) := by rfl

lemma equivTuple_lempelVertex_apply {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) (i : Fin (n - 1)) :
    DeBruijnVertex.equivTuple (ZMod k) (n - 1) (lempelVertex u) i =
      DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1 + 1, by omega⟩ -
        DeBruijnVertex.equivTuple (ZMod k) n u ⟨i.1, by omega⟩ := by
  rw [lempelVertex_def, Equiv.apply_symm_apply]

lemma equivTuple_lempelVertex_succ {k m : ℕ} (u : DeBruijnVertex (ZMod k) (m + 1)) :
    DeBruijnVertex.equivTuple (ZMod k) m (lempelVertex u) =
      lempelD (DeBruijnVertex.equivTuple (ZMod k) (m + 1) u) := by
  exact funext fun i ↦
    (equivTuple_lempelVertex_apply (n := m + 1) u i).trans (lempelD_apply _ i).symm

private lemma equivTuple_edgeSource_succ {α : Type*} {m : ℕ} (a : Fin (m + 1) → α) (i : Fin m) :
    DeBruijnVertex.equivTuple α m (edgeSource a) i = a ⟨i.1, by omega⟩ :=
  equivTuple_edgeSource (n := m + 1) a i

private lemma equivTuple_edgeTarget_succ {α : Type*} {m : ℕ} (a : Fin (m + 1) → α) (i : Fin m) :
    DeBruijnVertex.equivTuple α m (edgeTarget a) i = a ⟨i.1 + 1, by omega⟩ :=
  equivTuple_edgeTarget (n := m + 1) a i

/-- `lempelD` intertwines `edgeSource` with `lempelVertex`. -/
@[simp] theorem edgeSource_lempelD {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    edgeSource (lempelD a) = lempelVertex (edgeSource a) := by
  apply (DeBruijnVertex.equivTuple (ZMod k) (m - 1)).injective; ext i
  rw [equivTuple_edgeSource, equivTuple_lempelVertex_apply, equivTuple_edgeSource_succ,
    equivTuple_edgeSource_succ, lempelD_apply]

/-- `lempelD` intertwines `edgeTarget` with `lempelVertex`. -/
@[simp] theorem edgeTarget_lempelD {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    edgeTarget (lempelD a) = lempelVertex (edgeTarget a) := by
  apply (DeBruijnVertex.equivTuple (ZMod k) (m - 1)).injective; ext i
  rw [equivTuple_edgeTarget, equivTuple_lempelVertex_apply, equivTuple_edgeTarget_succ,
    equivTuple_edgeTarget_succ, lempelD_apply]

/-- Reversal anticommutativity `D(a^R) = -D(a)^R` of the Lempel map `lempelD`. -/
@[simp] theorem lempelD_tupleReverse {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    lempelD (tupleReverse a) = -tupleReverse (lempelD a) := by
  ext i; simp only [lempelD_apply, tupleReverse_apply, Pi.neg_apply, neg_sub]
  have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)).rev = ⟨i.rev.1 + 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h2 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)).rev = ⟨i.rev.1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  rw [h1, h2]

/-- Prefix-sum tuple reconstruction map `(x_0, b) ↦ (x_0, x_0 + b_0, ..., x_0 + ∑ b_j)` inverting
`lempelD` on fibers. -/
def lempelLiftTuple {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) : Fin (m + 1) → ZMod k :=
  fun i ↦ x₀ + ∑ j : Fin i.1, b ⟨j.1, by omega⟩

lemma lempelLiftTuple_def {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelLiftTuple x₀ b = fun i ↦ x₀ + ∑ j : Fin i.1, b ⟨j.1, by omega⟩ := by rfl

@[simp, grind =] lemma lempelLiftTuple_apply {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k)
    (i : Fin (m + 1)) : lempelLiftTuple x₀ b i = x₀ + ∑ j : Fin i.1, b ⟨j.1, by omega⟩ := by rfl

lemma lempelLiftTuple_zero {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelLiftTuple x₀ b 0 = x₀ := by
  rw [lempelLiftTuple_apply]; convert add_zero x₀
  exact Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.1 j.2).elim

@[simp] theorem lempelD_lempelLiftTuple {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelD (lempelLiftTuple x₀ b) = b := by
  ext i; rw [lempelD_apply, lempelLiftTuple_apply, lempelLiftTuple_apply]
  have hsum : (∑ j : Fin (i.1 + 1), b ⟨j.1, by omega⟩) =
      (∑ j : Fin i.1, b ⟨j.1, by omega⟩) + b i := by rw [Fin.sum_univ_castSucc]; simp
  rw [hsum]; ring

@[simp] theorem lempelLiftTuple_zero_lempelD {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    lempelLiftTuple (a 0) (lempelD a) = a := by
  have hrec : ∀ r : ℕ, ∀ hr : r < m + 1,
      a 0 + (∑ j : Fin r, lempelD a ⟨j.1, by omega⟩) = a ⟨r, hr⟩ := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr1; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← add_assoc, ih (by omega), lempelD_apply]; ring
  ext i; rw [lempelLiftTuple_apply, hrec i.1 i.2]

/-- Canonical fiber equivalence `ZMod k × E ≃ lempelD ⁻¹' E` for any `E : Set (Fin m → ZMod k)`. -/
def lempelPreimageEquiv {k m : ℕ} (E : Set (Fin m → ZMod k)) : ZMod k × E ≃ (lempelD ⁻¹' E) where
  toFun p := ⟨lempelLiftTuple p.1 p.2.1, by simp [p.2.2]⟩
  invFun a := (a.1 0, ⟨lempelD a.1, a.2⟩)
  left_inv p := Prod.ext (lempelLiftTuple_zero p.1 p.2.1)
    (Subtype.ext (lempelD_lempelLiftTuple p.1 p.2.1))
  right_inv a := Subtype.ext (lempelLiftTuple_zero_lempelD a.1)

/-- For `k ≥ 1`, the preimage `lempelD ⁻¹' E` has cardinality `k * E.ncard`. -/
theorem ncard_preimage_lempelD {k m : ℕ} (hk : 1 ≤ k) (E : Set (Fin m → ZMod k)) :
    (lempelD ⁻¹' E).ncard = k * E.ncard := by
  have : NeZero k := ⟨by omega⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (lempelPreimageEquiv E).symm, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

/-- Preimage under `lempelD` sends antinegasymmetric edge sets to antisymmetric edge sets. -/
theorem isAntisymmetricSet_preimage_lempelD {k m : ℕ} {E : Set (Fin m → ZMod k)}
    (hE : IsAntinegasymmetricSet E) : IsAntisymmetricSet (lempelD ⁻¹' E) := by
  rw [isAntisymmetricSet_iff]; intro a ha b hb hab
  exact isAntinegasymmetricSet_iff.mp hE (lempelD a) ha (lempelD b) hb
    (by rw [hab, lempelD_tupleReverse])

private lemma extendVertexRight_succ_apply {α : Type*} {m : ℕ}
    (u : DeBruijnVertex α m) (x : α) (i : Fin (m + 1)) :
    extendVertexRight (n := m + 1) u x i =
      if hi : i.1 < m then DeBruijnVertex.equivTuple α m u ⟨i.1, hi⟩ else x :=
  congrFun (extendVertexRight_def (n := m + 1) u x) i

private lemma extendVertexLeft_succ_apply {α : Type*} {m : ℕ}
    (x : α) (v : DeBruijnVertex α m) (i : Fin (m + 1)) :
    extendVertexLeft (n := m + 1) x v i =
      if h0 : i.1 = 0 then x
      else DeBruijnVertex.equivTuple α m v ⟨i.1 - 1, by have := i.2; omega⟩ :=
  congrFun (extendVertexLeft_def (n := m + 1) x v) i

private lemma lempelD_extendVertexRight {k n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex (ZMod k) n) (x : ZMod k) :
    lempelD (extendVertexRight (n := n + 1) u x) =
      extendVertexRight (lempelVertex u)
        (x - DeBruijnVertex.equivTuple (ZMod k) n u ⟨n - 1, by omega⟩) := by
  ext j
  rw [lempelD_apply, extendVertexRight_succ_apply, extendVertexRight_succ_apply,
    extendVertexRight_def]; dsimp only
  by_cases hj : j.1 < n - 1
  · have hj1 : j.1 + 1 < n := by omega
    simp only [hj, hj1, j.2, ↓reduceDIte, equivTuple_lempelVertex_apply]
  · have hj_eq : j.1 = n - 1 := by omega
    have hj1 : ¬ j.1 + 1 < n := by omega
    simp only [hj, hj1, j.2, ↓reduceDIte]
    exact congrArg (fun y ↦ x - DeBruijnVertex.equivTuple (ZMod k) n u y) (Fin.ext hj_eq)

private lemma lempelD_extendVertexLeft {k n : ℕ} (hn : 1 ≤ n)
    (x : ZMod k) (u : DeBruijnVertex (ZMod k) n) :
    lempelD (extendVertexLeft (n := n + 1) x u) =
      extendVertexLeft (DeBruijnVertex.equivTuple (ZMod k) n u ⟨0, by omega⟩ - x)
        (lempelVertex u) := by
  ext j
  rw [lempelD_apply, extendVertexLeft_succ_apply, extendVertexLeft_succ_apply,
    extendVertexLeft_def]; dsimp only
  by_cases hj0 : j.1 = 0
  · simp only [hj0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  · have hj1 : j.1 + 1 ≠ 0 := by omega
    simp only [hj0, hj1, ↓reduceDIte, equivTuple_lempelVertex_apply]
    rw [show (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = ⟨j.1 - 1 + 1, by omega⟩ by ext; dsimp; omega]

/-- For `n ≥ 2`, `subdigraphOfEdges (lempelD ⁻¹' E)` preserves out-degrees along `lempelVertex`. -/
theorem outDegree_subdigraphOfEdges_preimage_lempelD {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (E : Set (Fin n → ZMod k)) (u : DeBruijnVertex (ZMod k) n) :
    (subdigraphOfEdges (lempelD ⁻¹' E)).outDegree u =
      (subdigraphOfEdges E).outDegree (lempelVertex u) := by
  rw [(outDegree_subdigraphOfEdges (by omega : 2 ≤ n + 1) (lempelD ⁻¹' E) u).2,
    (outDegree_subdigraphOfEdges hn E (lempelVertex u)).2]
  let c := DeBruijnVertex.equivTuple (ZMod k) n u ⟨n - 1, by omega⟩
  have hset : {x : ZMod k | extendVertexRight (n := n + 1) u x ∈ lempelD ⁻¹' E} =
      (fun y : ZMod k ↦ y + c) '' {y : ZMod k | extendVertexRight (lempelVertex u) y ∈ E} := by
    ext x
    simp only [Set.mem_preimage, lempelD_extendVertexRight (by omega : 1 ≤ n), Set.mem_image]
    exact ⟨fun hx ↦ ⟨x - c, hx, sub_add_cancel x c⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [c, add_sub_cancel_right] using hy⟩
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective c)]

/-- For `n ≥ 2`, `subdigraphOfEdges (lempelD ⁻¹' E)` preserves in-degrees along `lempelVertex`. -/
theorem inDegree_subdigraphOfEdges_preimage_lempelD {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (E : Set (Fin n → ZMod k)) (u : DeBruijnVertex (ZMod k) n) :
    (subdigraphOfEdges (lempelD ⁻¹' E)).inDegree u =
      (subdigraphOfEdges E).inDegree (lempelVertex u) := by
  rw [(inDegree_subdigraphOfEdges (by omega : 2 ≤ n + 1) (lempelD ⁻¹' E) u).2,
    (inDegree_subdigraphOfEdges hn E (lempelVertex u)).2]
  let c₀ := DeBruijnVertex.equivTuple (ZMod k) n u ⟨0, by omega⟩
  have hinv : Involutive (fun y : ZMod k ↦ c₀ - y) := fun y ↦ sub_sub_self c₀ y
  have hset : {x : ZMod k | extendVertexLeft (n := n + 1) x u ∈ lempelD ⁻¹' E} =
      (fun y : ZMod k ↦ c₀ - y) '' {y : ZMod k | extendVertexLeft y (lempelVertex u) ∈ E} := by
    ext x
    simp only [Set.mem_preimage, lempelD_extendVertexLeft (by omega : 1 ≤ n), Set.mem_image]
    exact ⟨fun hx ↦ ⟨c₀ - x, hx, sub_sub_self c₀ x⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [c₀, sub_sub_self] using hy⟩
  rw [hset, Set.ncard_image_of_injective _ hinv.injective]

/-- For `n ≥ 2`, degree balance lifts from `subdigraphOfEdges E` to
`subdigraphOfEdges (lempelD ⁻¹' E)`. -/
theorem isBalanced_subdigraphOfEdges_preimage_lempelD {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {E : Set (Fin n → ZMod k)} (hbal : (subdigraphOfEdges E).IsBalanced) :
    (subdigraphOfEdges (lempelD ⁻¹' E)).IsBalanced := fun u ↦ by
  rw [inDegree_subdigraphOfEdges_preimage_lempelD hn,
    outDegree_subdigraphOfEdges_preimage_lempelD hn]; exact hbal (lempelVertex u)

/-- For `n ≥ 2`, vertex activity in `subdigraphOfEdges (lempelD ⁻¹' E)` is equivalent to vertex
activity of `lempelVertex u` in `subdigraphOfEdges E`. -/
theorem isActive_subdigraphOfEdges_preimage_lempelD_iff {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (E : Set (Fin n → ZMod k)) (u : DeBruijnVertex (ZMod k) n) :
    (subdigraphOfEdges (lempelD ⁻¹' E)).IsActive u ↔
      (subdigraphOfEdges E).IsActive (lempelVertex u) := by
  rw [Digraph.isActive_iff_outDegree_add_inDegree_pos,
    Digraph.isActive_iff_outDegree_add_inDegree_pos,
    outDegree_subdigraphOfEdges_preimage_lempelD hn,
    inDegree_subdigraphOfEdges_preimage_lempelD hn]

/-- Lempel lift of antinegasymmetric subdigraphs: for
`n ≥ 2` and `k ≥ 2`, if `E ⊆ (ZMod k)^n` is antinegasymmetric, then `E' = lempelD ⁻¹' E` has
cardinality `k * E.ncard`, is antisymmetric, induces a subdigraph of `B_k(n)`, preserves
out-degrees and in-degrees along `lempelVertex`, and preserves degree balance. -/
theorem lempelPreimage_antisymmetric_and_degrees {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hk : 2 ≤ k)
    {E : Set (Fin n → ZMod k)} (hE : IsAntinegasymmetricSet E) :
    (lempelD ⁻¹' E).ncard = k * E.ncard ∧ IsAntisymmetricSet (lempelD ⁻¹' E) ∧
      subdigraphOfEdges (lempelD ⁻¹' E) ≤ deBruijnDigraph (ZMod k) n ∧
      (∀ u : DeBruijnVertex (ZMod k) n,
        (subdigraphOfEdges (lempelD ⁻¹' E)).outDegree u =
          (subdigraphOfEdges E).outDegree (lempelVertex u) ∧
        (subdigraphOfEdges (lempelD ⁻¹' E)).inDegree u =
          (subdigraphOfEdges E).inDegree (lempelVertex u)) ∧
      ((subdigraphOfEdges E).IsBalanced → (subdigraphOfEdges (lempelD ⁻¹' E)).IsBalanced) := by
  exact ⟨ncard_preimage_lempelD (by omega : 1 ≤ k) E, isAntisymmetricSet_preimage_lempelD hE,
    subdigraphOfEdges_le_deBruijnDigraph (by omega : 2 ≤ n + 1) (lempelD ⁻¹' E),
    fun u ↦ ⟨outDegree_subdigraphOfEdges_preimage_lempelD hn E u,
      inDegree_subdigraphOfEdges_preimage_lempelD hn E u⟩,
    isBalanced_subdigraphOfEdges_preimage_lempelD hn⟩

end LempelLiftProperties

/-! ### Path lifting and connectivity of `D^{-1}(E_k(n - 1))` and `D^{-1}(X_k(n - 1))` -/

section LempelConnectivity

/-- Single-arc lifting along `lempelD`: for `n ≥ 1`, any arc `ub → vb` in `subdigraphOfEdges E` and
lift `u` of `ub` lifts to an arc `u → v` in `subdigraphOfEdges (lempelD ⁻¹' E)`. -/
theorem exists_adj_subdigraphOfEdges_preimage_lempelD {k n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ZMod k)} {ub vb : DeBruijnVertex (ZMod k) (n - 1)}
    (hadj : (subdigraphOfEdges E).Adj ub vb) {u : DeBruijnVertex (ZMod k) n}
    (hu : lempelVertex u = ub) :
    ∃ v : DeBruijnVertex (ZMod k) n,
      lempelVertex v = vb ∧ (subdigraphOfEdges (lempelD ⁻¹' E)).Adj u v := by
  obtain ⟨b, hbE, hbs, hbt⟩ := (subdigraphOfEdges_adj E ub vb).mp hadj
  let c := DeBruijnVertex.equivTuple (ZMod k) n u ⟨n - 1, by omega⟩
  let a : Fin (n + 1) → ZMod k := extendVertexRight (n := n + 1) u (b ⟨n - 1, by omega⟩ + c)
  have hDa : lempelD a = b := by
    dsimp only [a]; rw [lempelD_extendVertexRight hn, add_sub_cancel_right, hu, ← hbs]
    ext j; rw [extendVertexRight_def]
    by_cases hj : j.1 < n - 1
    · simp only [hj, ↓reduceDIte, equivTuple_edgeSource]
    · simp only [hj, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega))
  exact ⟨edgeTarget a, by rw [← edgeTarget_lempelD, hDa, hbt],
    (subdigraphOfEdges_adj _ _ _).mpr ⟨a, Set.mem_preimage.mpr (hDa.symm ▸ hbE),
      edgeSource_extendVertexRight (n := n + 1) _ _, rfl⟩⟩

/-- Directed walk lifting along `lempelD`: for `n ≥ 1`, any directed walk `ub →* vb` in
`subdigraphOfEdges E` and lift `u` of `ub` lifts to a directed walk `u →* v` in
`subdigraphOfEdges (lempelD ⁻¹' E)` with `lempelVertex v = vb`. -/
theorem exists_reflTransGen_subdigraphOfEdges_preimage_lempelD {k n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ZMod k)} {ub vb : DeBruijnVertex (ZMod k) (n - 1)}
    (hwalk : ReflTransGen (subdigraphOfEdges E).Adj ub vb) {u : DeBruijnVertex (ZMod k) n}
    (hu : lempelVertex u = ub) :
    ∃ v : DeBruijnVertex (ZMod k) n,
      lempelVertex v = vb ∧ ReflTransGen (subdigraphOfEdges (lempelD ⁻¹' E)).Adj u v := by
  induction hwalk with
  | refl => exact ⟨u, hu, .refl⟩
  | @tail xb yb _ hxy ih =>
    obtain ⟨w, hw, huw⟩ := ih
    obtain ⟨v, hv, hwv⟩ := exists_adj_subdigraphOfEdges_preimage_lempelD hn hxy hw
    exact ⟨v, hv, huw.tail hwv⟩

/-- Base staircase vertex `(0, 1, 2, ..., n - 1)` in `B_k(n)` lying over `(1, 1, ..., 1)`. -/
def lempelBaseVertex (k n : ℕ) : DeBruijnVertex (ZMod k) n :=
  (DeBruijnVertex.equivTuple (ZMod k) n).symm (fun i ↦ (i.1 : ZMod k))

lemma lempelBaseVertex_def (k n : ℕ) :
    lempelBaseVertex k n =
      (DeBruijnVertex.equivTuple (ZMod k) n).symm (fun i ↦ (i.1 : ZMod k)) := by rfl

lemma equivTuple_lempelBaseVertex (k n : ℕ) (i : Fin n) :
    DeBruijnVertex.equivTuple (ZMod k) n (lempelBaseVertex k n) i = (i.1 : ZMod k) := by
  rw [lempelBaseVertex_def, Equiv.apply_symm_apply]

private lemma extendVertexRight_eq_cyclicShift {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) (x : α) :
    extendVertexRight v x = cyclicShift 1 (extendVertexLeft x v) := by
  have : NeZero n := ⟨by omega⟩
  ext i; rw [extendVertexRight_def, cyclicShift_apply_mod, extendVertexLeft_def]
  by_cases hi : i.1 < n - 1
  · have hne0 : (i.1 + 1) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hi, hne0, ↓reduceDIte]
    exact congrArg (DeBruijnVertex.equivTuple α (n - 1) v)
      (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
  · simp [hi, show (i.1 + 1) % n = 0 by rw [show i.1 + 1 = n by omega, Nat.mod_self]]

private lemma isBalanced_lowerDigraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (lowerDigraph k n).IsBalanced := fun v ↦ by
  rw [lowerDigraph_def, (inDegree_subdigraphOfEdges hn _ v).2,
    (outDegree_subdigraphOfEdges hn _ v).2]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, mem_lowerPseudoweightEdges_iff,
    extendVertexRight_eq_cyclicShift (by omega : 1 ≤ n) v x, pseudoweight_cyclicShift]

private def onesVertex (k n : ℕ) : DeBruijnVertex (ZMod k) (n - 1) :=
  (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).symm (fun _ ↦ 1)

private lemma lempelVertex_lempelBaseVertex (k n : ℕ) :
    lempelVertex (lempelBaseVertex k n) = onesVertex k n := by
  apply (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).injective; ext i
  rw [equivTuple_lempelVertex_apply, equivTuple_lempelBaseVertex, equivTuple_lempelBaseVertex]
  simp only [onesVertex, Equiv.apply_symm_apply]; push_cast; ring

private lemma onesTuple_mem_lowerPseudoweightEdges {k n : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k) :
    (fun _ : Fin n ↦ (1 : ZMod k)) ∈ lowerPseudoweightEdges k n := by
  rw [mem_lowerPseudoweightEdges_iff, pseudoweight_def]
  simp only [symbolPseudoweight_one (by omega : 2 ≤ k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

private def stepAppendOne {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) :
    DeBruijnVertex (ZMod k) (n - 1) := edgeTarget (extendVertexRight v (1 : ZMod k))

private lemma pseudoweight_extendVertexRight_eq {k n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) (x : ZMod k) :
    pseudoweight (extendVertexRight v x) =
      (∑ i : Fin (n - 1),
        symbolPseudoweight k (DeBruijnVertex.equivTuple (ZMod k) (n - 1) v i)) +
      symbolPseudoweight k x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm] at hm; subst hm
  rw [pseudoweight_def, Fin.sum_univ_castSucc]; congr 1
  · refine Fintype.sum_congr _ _ fun i ↦ congrArg (symbolPseudoweight k) ?_
    rw [extendVertexRight_def]; simp [Fin.val_castSucc, i.2]
  · congr 1; rw [extendVertexRight_def]; simp [Fin.val_last]

private lemma pseudoweight_extendVertexLeft_eq {k n : ℕ} (hn : 1 ≤ n)
    (x : ZMod k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    pseudoweight (extendVertexLeft x v) = symbolPseudoweight k x +
      ∑ i : Fin (n - 1), symbolPseudoweight k (DeBruijnVertex.equivTuple (ZMod k) (n - 1) v i) := by
  rw [← pseudoweight_cyclicShift 1, ← extendVertexRight_eq_cyclicShift hn v x,
    pseudoweight_extendVertexRight_eq hn, add_comm]

private lemma reflTransGen_lowerDigraph_onesVertex {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hk : 3 ≤ k)
    {ub : DeBruijnVertex (ZMod k) (n - 1)} (hub : (lowerDigraph k n).IsActive ub) :
    ReflTransGen (lowerDigraph k n).Adj ub (onesVertex k n) := by
  have hbal := isBalanced_lowerDigraph (k := k) (by omega : 2 ≤ n)
  have hout_pos : 0 < (lowerDigraph k n).outDegree ub := by
    have hact := Digraph.isActive_iff_outDegree_add_inDegree_pos.mp hub
    have hdeg := hbal ub; omega
  obtain ⟨yb, hadj₀⟩ := Digraph.outDegree_pos_iff.mp hout_pos
  obtain ⟨e, he_mem, hes, -⟩ := (lowerDigraph_adj k n ub yb).mp hadj₀
  have he_eq : extendVertexRight ub (e ⟨n - 1, by omega⟩) = e := by
    rw [← hes]; ext i; rw [extendVertexRight_def]
    by_cases hi : i.1 < n - 1
    · simp only [hi, ↓reduceDIte, equivTuple_edgeSource]
    · simp only [hi, ↓reduceDIte]; exact congrArg e (Fin.ext (by dsimp; omega))
  let vWeight (v : DeBruijnVertex (ZMod k) (n - 1)) : ℚ :=
    ∑ i : Fin (n - 1), symbolPseudoweight k (DeBruijnVertex.equivTuple (ZMod k) (n - 1) v i)
  have hub_wt : vWeight ub + 1 < (k : ℚ) * n / 2 := by
    have hpw := mem_lowerPseudoweightEdges_iff.mp he_mem
    rw [← he_eq, pseudoweight_extendVertexRight_eq (by omega : 1 ≤ n)] at hpw
    have h1 := one_le_symbolPseudoweight hk (e ⟨n - 1, by omega⟩)
    dsimp only [vWeight]; linarith
  have hstep : ∀ v : DeBruijnVertex (ZMod k) (n - 1), vWeight v + 1 < (k : ℚ) * n / 2 →
      (lowerDigraph k n).Adj v (stepAppendOne v) ∧ vWeight (stepAppendOne v) ≤ vWeight v := by
    intro v hv; let b := extendVertexRight v (1 : ZMod k)
    have hb_pw : pseudoweight b = vWeight v + 1 := by
      rw [pseudoweight_extendVertexRight_eq (by omega : 1 ≤ n),
        symbolPseudoweight_one (by omega : 2 ≤ k)]
    have hb_left : extendVertexLeft (b ⟨0, by omega⟩) (stepAppendOne v) = b := by
      dsimp only [stepAppendOne, b]; ext i; rw [extendVertexLeft_def]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]; exact congrArg (extendVertexRight v 1) (Fin.ext h0.symm)
      · simp only [h0, ↓reduceDIte, equivTuple_edgeTarget]
        exact congrArg (extendVertexRight v 1) (Fin.ext (by dsimp; omega))
    have hpw_l := pseudoweight_extendVertexLeft_eq (by omega : 1 ≤ n)
      (b ⟨0, by omega⟩) (stepAppendOne v)
    rw [hb_left, hb_pw] at hpw_l; have h1 := one_le_symbolPseudoweight hk (b ⟨0, by omega⟩)
    exact ⟨(lowerDigraph_adj k n _ _).mpr
      ⟨b, mem_lowerPseudoweightEdges_iff.mpr (hb_pw ▸ hv), edgeSource_extendVertexRight v 1, rfl⟩,
      by dsimp only [vWeight] at hpw_l ⊢; linarith⟩
  have hiter : ∀ t : ℕ, ReflTransGen (lowerDigraph k n).Adj ub ((stepAppendOne^[t]) ub) ∧
      vWeight ((stepAppendOne^[t]) ub) ≤ vWeight ub := by
    intro t; induction t with
    | zero => exact ⟨.refl, le_refl _⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hadj_t, hle_t⟩ := hstep ((stepAppendOne^[t]) ub) (by linarith [ih.2])
      exact ⟨ih.1.tail hadj_t, hle_t.trans ih.2⟩
  have hones_tail : ∀ t : ℕ, t ≤ n - 1 → ∀ i : Fin (n - 1), (n - 1) - t ≤ i.1 →
      DeBruijnVertex.equivTuple (ZMod k) (n - 1) ((stepAppendOne^[t]) ub) i = 1 := by
    intro t; induction t with
    | zero => intro _ _ hi; omega
    | succ t ih =>
      intro ht i hi; rw [Function.iterate_succ_apply']; dsimp only [stepAppendOne]
      rw [equivTuple_edgeTarget, extendVertexRight_def]
      by_cases hi1 : i.1 + 1 < n - 1
      · simp only [hi1, ↓reduceDIte]; exact ih (by omega) ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
      · simp [hi1]
  have hend : (stepAppendOne^[n - 1]) ub = onesVertex k n := by
    apply (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).injective; ext i
    rw [hones_tail (n - 1) (le_refl _) i (by omega)]; simp [onesVertex]
  exact hend ▸ (hiter (n - 1)).1

private lemma reflTransGen_base_to_onesFiber {k n : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    {w : DeBruijnVertex (ZMod k) n} (hw : lempelVertex w = onesVertex k n) :
    ReflTransGen (subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n)).Adj
      (lempelBaseVertex k n) w := by
  let uFib (c : ZMod k) : DeBruijnVertex (ZMod k) n :=
    (DeBruijnVertex.equivTuple (ZMod k) n).symm (fun i ↦ c + (i.1 : ZMod k))
  have haOnes_mem := onesTuple_mem_lowerPseudoweightEdges hn hk
  have hadj_fib : ∀ c : ZMod k,
      (subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n)).Adj
        (uFib c) (uFib (c + 1)) := fun c ↦ by
    let a : Fin (n + 1) → ZMod k := fun i ↦ c + (i.1 : ZMod k)
    have hDa : lempelD a = fun _ ↦ 1 := by
      ext j; rw [lempelD_apply]; dsimp only [a]; push_cast; ring
    have hs : edgeSource a = uFib c := by
      apply (DeBruijnVertex.equivTuple (ZMod k) n).injective; ext i
      rw [equivTuple_edgeSource_succ]; dsimp only [uFib, a]; rw [Equiv.apply_symm_apply]
    have ht : edgeTarget a = uFib (c + 1) := by
      apply (DeBruijnVertex.equivTuple (ZMod k) n).injective; ext i
      rw [equivTuple_edgeTarget_succ]; dsimp only [uFib, a]; rw [Equiv.apply_symm_apply]
      push_cast; ring
    exact (subdigraphOfEdges_adj _ _ _).mpr
      ⟨a, by simpa [Set.mem_preimage, hDa] using haOnes_mem, hs, ht⟩
  have hwalk_fib : ∀ t : ℕ,
      ReflTransGen (subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n)).Adj
        (uFib 0) (uFib (t : ZMod k)) := by
    intro t; induction t with
    | zero => simp only [Nat.cast_zero]; exact .refl
    | succ t ih =>
      rw [show ((t + 1 : ℕ) : ZMod k) = (t : ZMod k) + 1 by push_cast; rfl]
      exact ih.tail (hadj_fib (t : ZMod k))
  have hubase : uFib 0 = lempelBaseVertex k n := by simp [uFib, lempelBaseVertex_def]
  let c₀ := DeBruijnVertex.equivTuple (ZMod k) n w ⟨0, by omega⟩
  have hw_eq : w = uFib c₀ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n); rw [Nat.add_comm] at hm; subst hm
    have hDw : lempelD (DeBruijnVertex.equivTuple (ZMod k) (m + 1) w) = fun _ ↦ 1 := by
      rw [← equivTuple_lempelVertex_succ, hw]; ext j; simp [onesVertex]
    have hlift := lempelLiftTuple_zero_lempelD (DeBruijnVertex.equivTuple (ZMod k) (m + 1) w)
    rw [hDw] at hlift
    apply (DeBruijnVertex.equivTuple (ZMod k) (m + 1)).injective; ext i
    rw [← hlift, lempelLiftTuple_apply]; dsimp only [uFib, c₀]; rw [Equiv.apply_symm_apply]
    simp [Finset.sum_const, nsmul_eq_mul]
  have : NeZero k := ⟨by omega⟩
  rw [← hubase, hw_eq, ← ZMod.natCast_zmod_val c₀]; exact hwalk_fib c₀.val

/-- Balance, activity of `lempelBaseVertex k n`, weak connectivity of active vertices, and Eulerian
property of `subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n)` for `n ≥ 3` and `k ≥ 3`. -/
theorem active_reachable_lempelPreimage_lowerPseudoweightEdges {k n : ℕ} [NeZero k]
    (hn : 3 ≤ n) (hk : 3 ≤ k) :
    let D₀ := subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n)
    D₀.IsBalanced ∧ D₀.IsActive (lempelBaseVertex k n) ∧
      (∀ u : DeBruijnVertex (ZMod k) n,
        D₀.IsActive u → D₀.toSimpleGraphInclusive.Reachable (lempelBaseVertex k n) u) ∧
      IsEulerianDigraph D₀ := by
  intro D₀
  have hbal₀ : D₀.IsBalanced := isBalanced_subdigraphOfEdges_preimage_lempelD (by omega : 2 ≤ n)
    (lowerDigraph_def k n ▸ isBalanced_lowerDigraph (by omega : 2 ≤ n))
  have hones_adj : (lowerDigraph k n).Adj (onesVertex k n) (onesVertex k n) := by
    rw [lowerDigraph_adj]; refine ⟨fun _ ↦ 1, onesTuple_mem_lowerPseudoweightEdges hn hk, ?_, ?_⟩
    · apply (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).injective; ext i
      rw [equivTuple_edgeSource]; simp [onesVertex]
    · apply (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).injective; ext i
      rw [equivTuple_edgeTarget]; simp [onesVertex]
  have hact_base : D₀.IsActive (lempelBaseVertex k n) := by
    rw [isActive_subdigraphOfEdges_preimage_lempelD_iff (by omega : 2 ≤ n),
      lempelVertex_lempelBaseVertex, ← lowerDigraph_def]
    exact Digraph.IsActive.of_adj_left hones_adj
  have hreach : ∀ u : DeBruijnVertex (ZMod k) n,
      D₀.IsActive u → D₀.toSimpleGraphInclusive.Reachable (lempelBaseVertex k n) u := fun u hu ↦ by
    have hub : (lowerDigraph k n).IsActive (lempelVertex u) := by
      rw [lowerDigraph_def]
      exact (isActive_subdigraphOfEdges_preimage_lempelD_iff (by omega : 2 ≤ n) _ u).mp hu
    have hwalk_down := reflTransGen_lowerDigraph_onesVertex hn hk hub
    rw [lowerDigraph_def] at hwalk_down
    obtain ⟨w, hw_ones, huw⟩ := exists_reflTransGen_subdigraphOfEdges_preimage_lempelD
      (by omega : 1 ≤ n) hwalk_down rfl
    exact (Digraph.reflTransGen_imp_reachable (reflTransGen_base_to_onesFiber hn hk hw_ones)).trans
      (Digraph.reflTransGen_imp_reachable huw).symm
  exact ⟨hbal₀, hact_base, hreach, isEulerianDigraph_iff.mpr ⟨hbal₀, lempelBaseVertex k n,
    (Digraph.exists_closed_isEulerianTrail_iff D₀ (lempelBaseVertex k n)).mpr ⟨hbal₀, hreach⟩⟩⟩

/-- Generalized Lempel connectivity and Eulerian lift:
for `n ≥ 3`, `k ≥ 3`, and any `X : Set (Fin n → ZMod k)` containing `lowerPseudoweightEdges k n`
such that `subdigraphOfEdges X` is Eulerian, every active vertex of
`subdigraphOfEdges (lempelD ⁻¹' X)` is weakly reachable from `lempelBaseVertex k n` and
`subdigraphOfEdges (lempelD ⁻¹' X)` is Eulerian. -/
theorem isEulerianDigraph_lempelPreimage_of_superset_lower {k n : ℕ} [NeZero k]
    (hn : 3 ≤ n) (hk : 3 ≤ k) {X : Set (Fin n → ZMod k)}
    (hsub : lowerPseudoweightEdges k n ⊆ X) (hX_eul : IsEulerianDigraph (subdigraphOfEdges X)) :
    (∀ u : DeBruijnVertex (ZMod k) n,
      (subdigraphOfEdges (lempelD ⁻¹' X)).IsActive u →
        (subdigraphOfEdges (lempelD ⁻¹' X)).toSimpleGraphInclusive.Reachable
          (lempelBaseVertex k n) u) ∧
      IsEulerianDigraph (subdigraphOfEdges (lempelD ⁻¹' X)) := by
  obtain ⟨hX_bal, v₀, p, hp⟩ := isEulerianDigraph_iff.mp hX_eul
  let D_X := subdigraphOfEdges (lempelD ⁻¹' X)
  have hDX_bal : D_X.IsBalanced :=
    isBalanced_subdigraphOfEdges_preimage_lempelD (by omega : 2 ≤ n) hX_bal
  have hmono_down : lowerDigraph k n ≤ subdigraphOfEdges X := fun u v h ↦ by
    obtain ⟨a, ha, hs, ht⟩ := (lowerDigraph_adj k n u v).mp h
    exact (subdigraphOfEdges_adj X u v).mpr ⟨a, hsub ha, hs, ht⟩
  have hmono_up : subdigraphOfEdges (lempelD ⁻¹' lowerPseudoweightEdges k n) ≤ D_X :=
    fun u v h ↦ by
      obtain ⟨a, ha, hs, ht⟩ := (subdigraphOfEdges_adj _ u v).mp h
      exact (subdigraphOfEdges_adj _ u v).mpr ⟨a, hsub ha, hs, ht⟩
  have hones_act_X : (subdigraphOfEdges X).IsActive (onesVertex k n) := by
    have hones_low : (lowerDigraph k n).IsActive (onesVertex k n) := by
      rw [lowerDigraph_def, ← lempelVertex_lempelBaseVertex]
      exact (isActive_subdigraphOfEdges_preimage_lempelD_iff (by omega : 2 ≤ n) _ _).mp
        (active_reachable_lempelPreimage_lowerPseudoweightEdges hn hk).2.1
    exact hones_low.mono hmono_down
  have hreach_DX : ∀ u : DeBruijnVertex (ZMod k) n,
      D_X.IsActive u → D_X.toSimpleGraphInclusive.Reachable (lempelBaseVertex k n) u :=
    fun u hu ↦ by
      have hub : (subdigraphOfEdges X).IsActive (lempelVertex u) :=
        (isActive_subdigraphOfEdges_preimage_lempelD_iff (by omega : 2 ≤ n) X u).mp hu
      have hwalk_X : ReflTransGen (subdigraphOfEdges X).Adj (lempelVertex u) (onesVertex k n) :=
        hX_bal.reflTransGen_iff_reachable.mpr
          ((hp.reachable_of_isActive hub).symm.trans (hp.reachable_of_isActive hones_act_X))
      obtain ⟨w, hw_ones, huw⟩ :=
        exists_reflTransGen_subdigraphOfEdges_preimage_lempelD (by omega : 1 ≤ n) hwalk_X rfl
      have hbw_DX : ReflTransGen D_X.Adj (lempelBaseVertex k n) w :=
        ReflTransGen.mono hmono_up _ _ (reflTransGen_base_to_onesFiber hn hk hw_ones)
      exact (Digraph.reflTransGen_imp_reachable hbw_DX).trans
        (Digraph.reflTransGen_imp_reachable huw).symm
  exact ⟨hreach_DX, isEulerianDigraph_iff.mpr ⟨hDX_bal, lempelBaseVertex k n,
    (Digraph.exists_closed_isEulerianTrail_iff D_X (lempelBaseVertex k n)).mpr
      ⟨hDX_bal, hreach_DX⟩⟩⟩

/-- Combined Lempel orientable-sequence construction: for `n ≥ 3`, `k ≥ 3`, and any
antinegasymmetric edge set `X ⊆ (ZMod k)^n` containing `lowerPseudoweightEdges k n` with
`subdigraphOfEdges X` Eulerian, there exists an orientable sequence of order `n + 1` over `ZMod k`
with minimal period `k * X.ncard`, and `k * X.ncard ≤ maxOSPeriod (n + 1) k`. -/
theorem exists_os_lempelPreimage_of_superset_lower {k n : ℕ} [NeZero k]
    (hn : 3 ≤ n) (hk : 3 ≤ k) {X : Set (Fin n → ZMod k)}
    (hsub : lowerPseudoweightEdges k n ⊆ X) (hX_anti : IsAntinegasymmetricSet X)
    (hX_eul : IsEulerianDigraph (subdigraphOfEdges X)) :
    (∃ S : ℕ → ZMod k,
        IsOrientableSequence k (n + 1) S ∧ Dynamics.seqMinimalPeriod S = k * X.ncard) ∧
      k * X.ncard ≤ maxOSPeriod (n + 1) k := by
  have hpre_ne : (lempelD ⁻¹' X).Nonempty := by
    refine ⟨fun i : Fin (n + 1) ↦ (i.1 : ZMod k), ?_⟩
    have hD : lempelD (fun i : Fin (n + 1) ↦ (i.1 : ZMod k)) = fun _ ↦ 1 := by
      ext j; rw [lempelD_apply]; push_cast; ring
    simpa [Set.mem_preimage, hD] using hsub (onesTuple_mem_lowerPseudoweightEdges hn hk)
  simpa [ncard_preimage_lempelD (by omega : 1 ≤ k) X] using
    exists_os_of_isEulerianDigraph (by omega : 2 ≤ k) (by omega : 2 ≤ n + 1) hpre_ne
      (isEulerianDigraph_lempelPreimage_of_superset_lower hn hk hsub hX_eul).2
      (isAntisymmetricSet_preimage_lempelD hX_anti)

end LempelConnectivity

end Papers.arxiv_2603_18646
