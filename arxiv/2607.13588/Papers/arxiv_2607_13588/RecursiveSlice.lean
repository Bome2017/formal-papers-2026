module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.RecursiveGrid

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codimension-Two Zero-Slice Cycle Assembly for Recursive Lifting

This module constructs the zero-slice Hamiltonian cycle `H` spanning all
`p ^ ((L - 1) + ((p - 2) * L - 1))` grid vectors `(Z, Y)` satisfying `Z (L - 1) = 0` and
`Y 0 (L - 1) = 0`, together with the interior jump witnesses along every valid coordinate axis
except `(1, L - 1)`, for Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.exists_zeroSlice_cycle`:
  for any odd prime `p ≥ 3`, block length `L ≥ 4`, and valid cyclic unit-step seed word family
  `X` satisfying the endpoint and `(a, a + 1, a + 2)` run hypotheses of
  `IsRecursiveSeedArrangement`, builds the merged valid cycle `H` over the zero slice `W_vecs`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

section ZeroSliceAssembly

private lemma grid_add_fst {p L : ℕ} (u v : Grid p L) (c : Fin L) :
    (u + v).1 c = u.1 c + v.1 c := rfl

private lemma grid_smul_fst {p L : ℕ} (a : ZMod p) (u : Grid p L) (c : Fin L) :
    (a • u).1 c = a * u.1 c := rfl

private lemma evalAxis_fst_eq_zero_of_ne {p L : ℕ} {ax : ℕ × Fin L} {c0 : Fin L}
    (hax : ax.1 = 0 → ax.2 ≠ c0) :
    (evalAxis (p := p) (L := L) ax).1 c0 = 0 := by
  rcases ax with ⟨k₀, c⟩
  rw [evalAxis_def, newtonVec_fst]
  cases k₀ with
  | zero => simp [Pi.single_eq_of_ne (hax rfl).symm]
  | succ _ => simp

private lemma list_mem_finRange_prod {p L : ℕ} (q : Fin (p - 2) × Fin L) :
    q ∈ List.finRange (p - 2) ×ˢ List.finRange L :=
  List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

private lemma shiftState_zero {p L r : ℕ} (s : LiftState p L r) :
    shiftState (0 : Grid p L) s = s := by
  rcases s with ⟨g, i⟩
  rw [shiftState_apply, add_zero]

private lemma map_shiftState_zero {p L r : ℕ} (H : List (LiftState p L r)) :
    H.map (shiftState (0 : Grid p L)) = H := by
  simpa using List.map_congr_left fun s _ ↦ shiftState_zero s

private lemma flatten_map_flatten {α β : Type*} (f : α → List β) (L : List (List α)) :
    (L.flatten.map f).flatten = (L.map (fun b ↦ (b.map f).flatten)).flatten := by
  induction L with
  | nil => simp
  | cons b tl ih =>
    rw [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, ih]

private lemma forall₂_map_self {α β γ : Type*} {R : β → γ → Prop} {l : List α}
    {f : α → β} {g : α → γ} (h : ∀ a ∈ l, R (f a) (g a)) :
    (l.map f).Forall₂ R (l.map g) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.forall₂_cons]
    exact ⟨h a (by simp), ih (fun x hx ↦ h x (by simp [hx]))⟩

private def extendVecs {p L : ℕ} (vecs : List (Grid p L)) (step : Grid p L) :
    List (Grid p L) :=
  ((List.range p).map fun q : ℕ ↦ vecs.map (fun v ↦ v + (q : ZMod p) • step)).flatten

private lemma mem_extendVecs {p L : ℕ} {vecs : List (Grid p L)} {step v : Grid p L}
    (hv : v ∈ vecs) {q : ℕ} (hq : q < p) :
    v + (q : ZMod p) • step ∈ extendVecs vecs step := by
  dsimp [extendVecs]
  rw [List.mem_flatten]
  exact ⟨vecs.map (fun w ↦ w + (q : ZMod p) • step),
    List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩,
    List.mem_map.mpr ⟨v, hv, rfl⟩⟩

private lemma mem_extendVecs_decomp {p L : ℕ} {vecs : List (Grid p L)} {step u : Grid p L}
    (hu : u ∈ extendVecs vecs step) :
    ∃ q < p, ∃ w ∈ vecs, w + (q : ZMod p) • step = u := by
  dsimp [extendVecs] at hu
  rw [List.mem_flatten] at hu
  obtain ⟨b, hb, hub⟩ := hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hub
  exact ⟨q, List.mem_range.mp hq, w, hw, rfl⟩

private lemma extendVecs_length {p L : ℕ} (vecs : List (Grid p L)) (step : Grid p L) :
    (extendVecs vecs step).length = p * vecs.length := by
  dsimp [extendVecs]
  rw [List.length_flatten, List.map_map]
  have hconst : (List.range p).map
      (List.length ∘ fun q : ℕ ↦ vecs.map (fun v ↦ v + (q : ZMod p) • step)) =
      List.replicate p vecs.length := by
    apply List.ext_getElem <;> simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

private lemma extendVecs_nodup {p L : ℕ} (hp : p.Prime) {done : List (ℕ × Fin L)}
    {vecs : List (Grid p L)} {ax : ℕ × Fin L} {α : ZMod p}
    (hvn : vecs.Nodup) (hvs : ∀ v ∈ vecs, InSpan done v)
    (hvalid : isValidAxis p L ax) (hnot : ax ∉ done) (hα : α ≠ 0) :
    (extendVecs vecs (α • evalAxis ax)).Nodup := by
  dsimp [extendVecs]
  refine nodup_flatten_of_nodup_and_disjoint ?_ ?_
  · intro b hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
    exact hvn.map fun v₁ v₂ h ↦ add_right_cancel h
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    intro x hx₁ hx₂
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨v₂, hv₂, heq⟩ := List.mem_map.mp hx₂
    have heq' : v₁ + ((i : ZMod p) * α) • evalAxis ax =
        v₂ + ((j : ZMod p) * α) • evalAxis ax := by
      simpa only [smul_smul] using heq.symm
    obtain ⟨hij_eq, -⟩ :=
      eq_add_smul_evalAxis_inj hp (hvs v₁ hv₁) (hvs v₂ hv₂) hvalid hnot hα hi hj heq'
    exact hij.ne hij_eq

private lemma extendVecs_inSpan {p L : ℕ} {done : List (ℕ × Fin L)}
    {vecs : List (Grid p L)} {ax : ℕ × Fin L} {α : ZMod p}
    (hvs : ∀ v ∈ vecs, InSpan done v) (hvalid : isValidAxis p L ax) :
    ∀ v ∈ extendVecs vecs (α • evalAxis ax), InSpan (ax :: done) v := by
  intro v' hv'
  obtain ⟨q, _, v, hv, rfl⟩ := mem_extendVecs_decomp hv'
  rw [smul_smul]
  exact add_smul_evalAxis_inSpan (hvs v hv) hvalid ((q : ZMod p) * α)

private lemma perm_flatten_extendVecs {p L r : ℕ} (step : Grid p L)
    (vecs : List (Grid p L)) (H : List (LiftState p L r))
    (hp : H.Perm (vecs.map (baseCycle (r := r))).flatten) :
    (((List.range p).map fun q : ℕ ↦ H.map (shiftState ((q : ZMod p) • step))).flatten).Perm
      ((extendVecs vecs step).map (baseCycle (r := r))).flatten := by
  dsimp [extendVecs]
  rw [flatten_map_flatten (baseCycle (r := r)), List.map_map]
  refine List.Perm.flatten_congr (forall₂_map_self fun q _ ↦ ?_)
  change (H.map (shiftState ((q : ZMod p) • step))).Perm
    ((vecs.map (fun v ↦ v + (q : ZMod p) • step)).map (baseCycle (r := r))).flatten
  have h1 := hp.map (shiftState ((q : ZMod p) • step))
  have heq :
      (((vecs.map (baseCycle (r := r))).flatten).map (shiftState ((q : ZMod p) • step))) =
      ((vecs.map (fun v ↦ v + (q : ZMod p) • step)).map (baseCycle (r := r))).flatten := by
    rw [List.map_flatten, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ ↦ baseCycle_map_shiftState v ((q : ZMod p) • step)
  rwa [← heq]

private lemma mergeAxis {p L r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hr_pos : 0 < r) {a : ℕ} (ha : a + 2 < r)
    {X : Fin r → Fin L → ZMod p}
    (hstep : ∀ i : Fin r, hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr_pos⟩) = 1)
    {done : List (ℕ × Fin L)} {vecs : List (Grid p L)} {H : List (LiftState p L r)}
    {ax : ℕ × Fin L} {m : ℕ} (hm : m + 1 < r) (hma : m ≠ a) (hma1 : m ≠ a + 1)
    (hX_m : X ⟨m, Nat.lt_of_succ_lt hm⟩ ax.2 ≠ X ⟨m + 1, hm⟩ ax.2)
    (hval : isValidAxis p L ax) (hnot : ax ∉ done)
    (hvn : vecs.Nodup) (hvl : vecs.length = p ^ done.length) (hvs : ∀ v ∈ vecs, InSpan done v)
    (hhe : ∃ hne : H ≠ [],
      H.head hne = (0, ⟨0, hr_pos⟩) ∧
      H.getLast hne = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩))
    (hv : IsValidCycle (liftAdj X) H)
    (hperm : H.Perm (vecs.map baseCycle).flatten)
    (h0 : [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H)
    (huv : ∀ u ∈ vecs,
      [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H)
    (cutV : Grid p L)
    (hcut_edg : [(cutV, ⟨m, Nat.lt_of_succ_lt hm⟩), (cutV, ⟨m + 1, hm⟩)] <:+: H) :
    let α := X ⟨m + 1, hm⟩ ax.2 - X ⟨m, Nat.lt_of_succ_lt hm⟩ ax.2
    let step_ax : Grid p L := α • evalAxis ax
    let vecs' := extendVecs vecs step_ax
    α ≠ 0 ∧
    ∃ H' : List (LiftState p L r),
      vecs'.Nodup ∧
      vecs'.length = p ^ (ax :: done).length ∧
      (∀ v ∈ vecs', InSpan (ax :: done) v) ∧
      (∃ hne' : H' ≠ [],
        H'.head hne' = (0, ⟨0, hr_pos⟩) ∧
        H'.getLast hne' = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩)) ∧
      IsValidCycle (liftAdj X) H' ∧
      H'.Perm (vecs'.map baseCycle).flatten ∧
      [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H' ∧
      (∀ u ∈ vecs',
        [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H') ∧
      (∀ {w : Grid p L} {q : ℕ} {i₁ i₂ : Fin r}, q < p → (w ≠ cutV ∨ i₁.1 ≠ m) →
        [(w, i₁), (w, i₂)] <:+: H →
        [(w + (q : ZMod p) • step_ax, i₁), (w + (q : ZMod p) • step_ax, i₂)] <:+: H') ∧
      (∀ {p₁ p₂ : LiftState p L r}, [p₁, p₂] <:+: H → p₁.1 ≠ cutV → [p₁, p₂] <:+: H') ∧
      ∃ hj : ax.1 * L + ax.2.1 < p * L,
        [(cutV, ⟨m, Nat.lt_of_succ_lt hm⟩), (cutV + step_ax, ⟨m + 1, hm⟩)] <:+: H' ∧
        liftAdj X (cutV, ⟨m, Nat.lt_of_succ_lt hm⟩) (cutV + step_ax, ⟨m + 1, hm⟩) ∧
        evalLiftState X (cutV, ⟨m, Nat.lt_of_succ_lt hm⟩) ⟨ax.1 * L + ax.2.1, hj⟩ ≠
          evalLiftState X (cutV + step_ax, ⟨m + 1, hm⟩) ⟨ax.1 * L + ax.2.1, hj⟩ := by
  let k₀ := ax.1
  let c := ax.2
  have hk₀_lt : k₀ < p - 1 := by
    rw [isValidAxis_def] at hval
    rcases hval with ⟨hk, _⟩ | ⟨_, hk⟩
    · dsimp [k₀]; omega
    · exact hk
  let α : ZMod p := X ⟨m + 1, hm⟩ c - X ⟨m, Nat.lt_of_succ_lt hm⟩ c
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr hX_m.symm
  let step_ax : Grid p L := α • evalAxis ax
  have hstep_ax_eq : step_ax = newtonVec p L k₀ c α := by
    dsimp [step_ax, k₀, c]; rw [evalAxis_def, ← newtonVec_smul, mul_one]
  let vecs' := extendVecs vecs step_ax
  have hvs_nd : vecs'.Nodup := extendVecs_nodup hp hvn hvs hval hnot hα_ne
  have hvs_len : vecs'.length = p ^ (ax :: done).length := by
    rw [List.length_cons, pow_succ', ← hvl]; exact extendVecs_length vecs step_ax
  have hvs_span : ∀ v ∈ vecs', InSpan (ax :: done) v := extendVecs_inSpan hvs hval
  let C : ℕ → List (LiftState p L r) := fun q ↦ H.map (shiftState ((q : ZMod p) • step_ax))
  let u : ℕ → LiftState p L r :=
    fun q ↦ (cutV + (q : ZMod p) • step_ax, ⟨m, Nat.lt_of_succ_lt hm⟩)
  let v : ℕ → LiftState p L r := fun q ↦ (cutV + (q : ZMod p) • step_ax, ⟨m + 1, hm⟩)
  have hC0 : C 0 = H := by
    dsimp [C]; rw [Nat.cast_zero, zero_smul]; exact map_shiftState_zero H
  have hcyc : ∀ q < p, IsValidCycle (liftAdj X) (C q) :=
    fun q _ ↦ isValidCycle_map_shiftState _ hv
  have hedg : ∀ q < p, [u q, v q] <:+: C q := fun q _ ↦ by
    obtain ⟨l₁, l₂, hl⟩ := hcut_edg
    refine ⟨l₁.map (shiftState ((q : ZMod p) • step_ax)),
      l₂.map (shiftState ((q : ZMod p) • step_ax)), ?_⟩
    have hl' := congrArg (List.map (shiftState ((q : ZMod p) • step_ax))) hl
    simpa [List.map_append, C, u, v] using hl'
  have hjmp_spec : ∀ q < p,
      let hj : k₀ * L + c.1 < p * L := by
        calc k₀ * L + c.1 < (k₀ + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
          _ ≤ p * L := Nat.mul_le_mul_right L (by omega)
      liftAdj X (u q) (v ((q + 1) % p)) ∧
        evalLiftState X (u q) ⟨k₀ * L + c.1, hj⟩ ≠
          evalLiftState X (v ((q + 1) % p)) ⟨k₀ * L + c.1, hj⟩ := fun q _ ↦ by
    have hdist_m : hammingDist (X ⟨m, Nat.lt_of_succ_lt hm⟩) (X ⟨m + 1, hm⟩) = 1 := by
      have h := hstep ⟨m, Nat.lt_of_succ_lt hm⟩
      have hnext : (⟨(m + 1) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = ⟨m + 1, hm⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm)
      rwa [hnext] at h
    have hjump :=
      liftAdj_newton_jump hp hp3 hL hk₀_lt hdist_m hX_m (cutV + (q : ZMod p) • step_ax)
    have hgrid : (cutV + (q : ZMod p) • step_ax) + newtonVec p L k₀ c α =
        cutV + (((q + 1) % p : ℕ) : ZMod p) • step_ax := by
      rw [← hstep_ax_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        ← add_assoc]
    dsimp only [u, v]
    dsimp only [k₀, c, α] at hgrid ⊢
    rwa [← hgrid]
  obtain ⟨H', ⟨hne', _, hhd', hlst'⟩, hv', hp_perm', hjmp_inf, hpres_pair, hpres_trip⟩ :=
    exists_pWay_cycle_merge hp3 C u v hcyc hedg (fun q hq ↦ (hjmp_spec q hq).1)
  have hhe' : ∃ hne : H' ≠ [], H'.head hne = (0, ⟨0, hr_pos⟩) ∧
      H'.getLast hne = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) := by
    rcases hhe with ⟨hne, hhd, hlst⟩
    refine ⟨hne', ?_, ?_⟩
    · rw [hhd']; simp only [hC0]; exact hhd
    · rw [hlst']; simp only [hC0]; exact hlst
  have hperm' : H'.Perm (vecs'.map baseCycle).flatten :=
    hp_perm'.trans (perm_flatten_extendVecs step_ax vecs H hperm)
  have h0' : [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H' := by
    refine hpres_trip (by omega : 0 < p) (by rw [hC0]; exact h0) ?_ ?_
    · intro heq; exact hma (congrArg Fin.val (congrArg Prod.snd heq))
    · intro heq; exact hma1 (congrArg Fin.val (congrArg Prod.snd heq))
  have hshift_pres : ∀ {w : Grid p L} {q : ℕ} {i₁ i₂ : Fin r},
      q < p → (w ≠ cutV ∨ i₁.1 ≠ m) → [(w, i₁), (w, i₂)] <:+: H →
      [(w + (q : ZMod p) • step_ax, i₁), (w + (q : ZMod p) • step_ax, i₂)] <:+: H' := by
    intro w q i₁ i₂ hq hdisj hin
    obtain ⟨l₁, l₂, hl⟩ := hin
    have hCq : [(w + (q : ZMod p) • step_ax, i₁),
        (w + (q : ZMod p) • step_ax, i₂)] <:+: C q := by
      refine ⟨l₁.map (shiftState ((q : ZMod p) • step_ax)),
        l₂.map (shiftState ((q : ZMod p) • step_ax)), ?_⟩
      have hl' := congrArg (List.map (shiftState ((q : ZMod p) • step_ax))) hl
      simpa [List.map_append, C] using hl'
    refine hpres_pair hq hCq fun heq ↦ ?_
    rcases hdisj with hw | hi
    · exact hw (add_right_cancel (congrArg Prod.fst heq))
    · exact hi (congrArg Fin.val (congrArg Prod.snd heq))
  have huv' : ∀ u' ∈ vecs',
      [(u', ⟨a, by omega⟩), (u', ⟨a + 1, by omega⟩), (u', ⟨a + 2, ha⟩)] <:+: H' := by
    intro u' hu'
    obtain ⟨q, hq, w, hw, rfl⟩ := mem_extendVecs_decomp hu'
    obtain ⟨l₁, l₂, hl⟩ := huv w hw
    have ht_Cq :
        [(w + (q : ZMod p) • step_ax, ⟨a, by omega⟩),
          (w + (q : ZMod p) • step_ax, ⟨a + 1, by omega⟩),
          (w + (q : ZMod p) • step_ax, ⟨a + 2, ha⟩)] <:+: C q := by
      refine ⟨l₁.map (shiftState ((q : ZMod p) • step_ax)),
        l₂.map (shiftState ((q : ZMod p) • step_ax)), ?_⟩
      have hl' := congrArg (List.map (shiftState ((q : ZMod p) • step_ax))) hl
      simpa [List.map_append, C] using hl'
    exact hpres_trip hq ht_Cq
      (fun heq ↦ hma (congrArg Fin.val (congrArg Prod.snd heq)))
      (fun heq ↦ hma1 (congrArg Fin.val (congrArg Prod.snd heq)))
  have hpair_pres : ∀ {p₁ p₂ : LiftState p L r}, [p₁, p₂] <:+: H → p₁.1 ≠ cutV → [p₁, p₂] <:+: H' :=
    fun hin hne ↦ hpres_pair (by omega : 0 < p) (by rw [hC0]; exact hin)
      (fun heq ↦ hne (by simpa [u] using congrArg Prod.fst heq))
  have hjmp0 := hjmp_spec 0 (by omega : 0 < p)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < p)] at hjmp0
  have hu0_eq : u 0 = (cutV, ⟨m, Nat.lt_of_succ_lt hm⟩) := by simp [u]
  have hv1_eq : v 1 = (cutV + step_ax, ⟨m + 1, hm⟩) := by simp [v]
  rw [hu0_eq, hv1_eq] at hjmp_inf hjmp0
  exact ⟨hα_ne, H', hvs_nd, hvs_len, hvs_span, hhe', hv', hperm', h0', huv', hshift_pres,
    hpair_pres, ⟨_, hjmp_inf, hjmp0⟩⟩

private def threeOffs {p L : ℕ} (base step : Grid p L) : List (Grid p L) :=
  (List.range 3).map fun q : ℕ ↦ base + (q : ZMod p) • step

private lemma threeOffs_nodup {p L : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {done : List (ℕ × Fin L)} {ax : ℕ × Fin L} {α : ZMod p} {δ₁ step_ax : Grid p L}
    (hδ₁_span : InSpan done δ₁) (hax_val : isValidAxis p L ax) (hax_not : ax ∉ done)
    (hα : α ≠ 0) (hstep_eq : step_ax = α • evalAxis ax) :
    (threeOffs δ₁ step_ax).Nodup := by
  refine List.Nodup.map_on (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at hq₁ hq₂
  have heq' : δ₁ + ((q₁ : ZMod p) * α) • evalAxis ax =
      δ₁ + ((q₂ : ZMod p) * α) • evalAxis ax := by
    simpa only [hstep_eq, smul_smul] using heq
  exact (eq_add_smul_evalAxis_inj hp hδ₁_span hδ₁_span hax_val hax_not hα
    (by omega) (by omega) heq').1

private lemma not_mem_threeOffs_of_ne {p L : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {done : List (ℕ × Fin L)} {ax : ℕ × Fin L} {α : ZMod p} {v δ₁ step_ax : Grid p L}
    (hv_span : InSpan done v) (hδ₁_span : InSpan done δ₁) (hax_val : isValidAxis p L ax)
    (hax_not : ax ∉ done) (hα : α ≠ 0) (hstep_eq : step_ax = α • evalAxis ax)
    (hne : v ≠ δ₁) : v ∉ threeOffs δ₁ step_ax := by
  intro hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  rw [List.mem_range] at hq
  have heq' : v + (((0 : ℕ) : ZMod p) * α) • evalAxis ax =
      δ₁ + ((q : ZMod p) * α) • evalAxis ax := by
    simpa only [Nat.cast_zero, zero_mul, zero_smul, add_zero, hstep_eq, smul_smul] using heq.symm
  exact hne (eq_add_smul_evalAxis_inj hp hv_span hδ₁_span hax_val hax_not hα
    (by omega : (0 : ℕ) < p) (by omega : q < p) heq').2

private lemma fold_restAxes {p L r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hr_pos : 0 < r) {a : ℕ} (ha : a + 2 < r)
    {X : Fin r → Fin L → ZMod p}
    (hstep : ∀ i : Fin r, hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ hr_pos⟩) = 1)
    (c0 : Fin L) (α₀ : ZMod p) (hα₀ : α₀ ≠ 0)
    (u1 : Grid p L) (hu1_c0 : u1.1 c0 = 0)
    (m_last : ℕ) (hm_last : m_last + 1 < r)
    (mEdge : Fin L → ℕ)
    (hmEdge_spec : ∀ c : Fin L, ∃ hm : mEdge c + 1 < r,
      mEdge c ≠ a ∧ mEdge c ≠ a + 1 ∧
      X ⟨mEdge c, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨mEdge c + 1, hm⟩ c)
    (rest : List (ℕ × Fin L)) :
    ∀ (done : List (ℕ × Fin L)) (vecs safeOffs : List (Grid p L)) (H : List (LiftState p L r)),
      (∀ ax ∈ rest, isValidAxis p L ax ∧ (ax.1 = 0 → ax.2 ≠ c0)) →
      rest.Nodup →
      (∀ ax ∈ rest, ax ∉ done) →
      vecs.Nodup →
      vecs.length = p ^ done.length →
      (∀ v ∈ vecs, InSpan done v) →
      u1 ∈ vecs →
      safeOffs.Nodup →
      safeOffs.length = 3 →
      (∀ δ ∈ safeOffs, δ ∈ vecs ∧ δ.1 c0 = 2 * α₀) →
      (∃ hne : H ≠ [],
        H.head hne = (0, ⟨0, hr_pos⟩) ∧
        H.getLast hne = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩)) →
      IsValidCycle (liftAdj X) H →
      H.Perm (vecs.map baseCycle).flatten →
      [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H →
      (∀ u ∈ vecs,
        [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H) →
      [(u1, ⟨m_last, Nat.lt_of_succ_lt hm_last⟩), (u1, ⟨m_last + 1, hm_last⟩)] <:+: H →
      (∀ δ ∈ safeOffs, ∀ c : Fin L,
        [(δ, ⟨mEdge c, Nat.lt_of_succ_lt (hmEdge_spec c).1⟩),
          (δ, ⟨mEdge c + 1, (hmEdge_spec c).1⟩)] <:+: H) →
      (∀ ax ∈ done, ∃ p1 p2 : LiftState p L r,
        [p1, p2] <:+: H ∧ p1.1 ∈ vecs ∧ p1.1 ≠ u1 ∧ p1.1 ∉ safeOffs ∧
        p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
        ∃ hj : ax.1 * L + ax.2.1 < p * L,
          liftAdj X p1 p2 ∧
          evalLiftState X p1 ⟨ax.1 * L + ax.2.1, hj⟩ ≠
            evalLiftState X p2 ⟨ax.1 * L + ax.2.1, hj⟩) →
      ∃ (vecs' : List (Grid p L)) (H' : List (LiftState p L r)),
        u1 ∈ vecs' ∧
        vecs'.Nodup ∧
        vecs'.length = p ^ (done.length + rest.length) ∧
        (∀ v ∈ vecs', InSpan (rest ++ done) v) ∧
        (∃ hne' : H' ≠ [],
          H'.head hne' = (0, ⟨0, hr_pos⟩) ∧
          H'.getLast hne' = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩)) ∧
        IsValidCycle (liftAdj X) H' ∧
        H'.Perm (vecs'.map baseCycle).flatten ∧
        [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H' ∧
        (∀ u ∈ vecs',
          [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H') ∧
        [(u1, ⟨m_last, Nat.lt_of_succ_lt hm_last⟩), (u1, ⟨m_last + 1, hm_last⟩)] <:+: H' ∧
        (∀ ax, ax ∈ rest ∨ ax ∈ done → ∃ p1 p2 : LiftState p L r,
          [p1, p2] <:+: H' ∧ p1.1 ∈ vecs' ∧ p1.1 ≠ u1 ∧
          p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
          ∃ hj : ax.1 * L + ax.2.1 < p * L,
            liftAdj X p1 p2 ∧
            evalLiftState X p1 ⟨ax.1 * L + ax.2.1, hj⟩ ≠
              evalLiftState X p2 ⟨ax.1 * L + ax.2.1, hj⟩) ∧
        (∃ δ ∈ vecs', δ ≠ 0 ∧ ∀ c : Fin L,
          [(δ, ⟨mEdge c, Nat.lt_of_succ_lt (hmEdge_spec c).1⟩),
            (δ, ⟨mEdge c + 1, (hmEdge_spec c).1⟩)] <:+: H') := by
  induction rest with
  | nil =>
    intro done vecs safeOffs H _ _ _ hvn hvl hvs hu1 _ hsl hss hhe hv hperm h0 huv hm hsafe hj
    refine ⟨vecs, H, hu1, hvn, hvl, hvs, hhe, hv, hperm, h0, huv, hm, ?_, ?_⟩
    · rintro ax (h | h)
      · simp at h
      · obtain ⟨p1, p2, hin, hpv, hpu, _, hpa, hpa1, hjx⟩ := hj ax h
        exact ⟨p1, p2, hin, hpv, hpu, hpa, hpa1, hjx⟩
    · rcases safeOffs with _ | ⟨δ₀, tlSafe⟩
      · simp at hsl
      · have : Fact p.Prime := ⟨hp⟩
        have hδ₀_in : δ₀ ∈ δ₀ :: tlSafe := by simp
        have hδ₀_mem : δ₀ ∈ vecs := (hss δ₀ hδ₀_in).1
        have hδ₀_c0 : δ₀.1 c0 = 2 * α₀ := (hss δ₀ hδ₀_in).2
        have hδ₀_ne0 : δ₀ ≠ 0 := fun h ↦ by
          have hc : δ₀.1 c0 = 0 := by rw [h]; rfl
          rw [hδ₀_c0] at hc
          exact mul_ne_zero (zmod_two_ne_zero hp3) hα₀ hc
        exact ⟨δ₀, hδ₀_mem, hδ₀_ne0, hsafe δ₀ hδ₀_in⟩
  | cons ax tl ih =>
    intro done vecs safeOffs H hval hnd hdisj hvn hvl hvs hu1 hsn hsl hss
      hhe hv hperm h0 huv hm hsafe hj
    have : Fact p.Prime := ⟨hp⟩
    have hax_prop := hval ax (by simp)
    have hax_val : isValidAxis p L ax := hax_prop.1
    have hax_c0 : (evalAxis (p := p) (L := L) ax).1 c0 = 0 :=
      evalAxis_fst_eq_zero_of_ne hax_prop.2
    have hax_not_done : ax ∉ done := hdisj ax (by simp)
    have htl_val : ∀ x ∈ tl, isValidAxis p L x ∧ (x.1 = 0 → x.2 ≠ c0) :=
      fun x hx ↦ hval x (by simp [hx])
    have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hax_not_tl : ax ∉ tl := (List.nodup_cons.mp hnd).1
    have htl_disj : ∀ x ∈ tl, x ∉ ax :: done := fun x hx hmem ↦ by
      rcases List.mem_cons.mp hmem with rfl | hx_done
      · exact hax_not_tl hx
      · exact hdisj x (by simp [hx]) hx_done
    rcases safeOffs with _ | ⟨δ₀, _ | ⟨δ₁, rest_safe⟩⟩
    · simp at hsl
    · simp at hsl
    have hδ₀_in : δ₀ ∈ δ₀ :: δ₁ :: rest_safe := by simp
    have hδ₁_in : δ₁ ∈ δ₀ :: δ₁ :: rest_safe := by simp
    have hδ₀_mem : δ₀ ∈ vecs := (hss δ₀ hδ₀_in).1
    have hδ₀_c0 : δ₀.1 c0 = 2 * α₀ := (hss δ₀ hδ₀_in).2
    have hδ₁_mem : δ₁ ∈ vecs := (hss δ₁ hδ₁_in).1
    have hδ₁_c0 : δ₁.1 c0 = 2 * α₀ := (hss δ₁ hδ₁_in).2
    have hδ₀_ne_δ₁ : δ₀ ≠ δ₁ := fun heq ↦ by subst heq; simp at hsn
    have hm_c := hmEdge_spec ax.2
    obtain ⟨hα_ne, H', hvs_nd, hvs_len, hvs_span, hhe', hv', hperm', h0', huv', hshift_pres,
        hpair_pres, hj_ax, hjmp_inf, hjmp_adj, hjmp_diff⟩ :=
      mergeAxis hp hp3 hL hr_pos ha hstep hm_c.1 hm_c.2.1 hm_c.2.2.1 hm_c.2.2.2
        hax_val hax_not_done hvn hvl hvs hhe hv hperm h0 huv δ₀ (hsafe δ₀ hδ₀_in ax.2)
    set α : ZMod p :=
      X ⟨mEdge ax.2 + 1, hm_c.1⟩ ax.2 - X ⟨mEdge ax.2, Nat.lt_of_succ_lt hm_c.1⟩ ax.2
    set step_ax : Grid p L := α • evalAxis ax
    set vecs_step := extendVecs vecs step_ax
    have hstep_ax_c0 : step_ax.1 c0 = 0 := by rw [grid_smul_fst, hax_c0, mul_zero]
    have hu1_step : u1 ∈ vecs_step := by simpa using mem_extendVecs hu1 (by omega : 0 < p)
    let safeOffs' : List (Grid p L) := threeOffs δ₁ step_ax
    have hsn' : safeOffs'.Nodup :=
      threeOffs_nodup hp hp3 (hvs δ₁ hδ₁_mem) hax_val hax_not_done hα_ne rfl
    have hsl' : safeOffs'.length = 3 := by simp [safeOffs', threeOffs]
    have hss' : ∀ δ ∈ safeOffs', δ ∈ vecs_step ∧ δ.1 c0 = 2 * α₀ := by
      rintro _ hδ
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hδ
      rw [List.mem_range] at hq
      refine ⟨mem_extendVecs hδ₁_mem (by omega), ?_⟩
      rw [grid_add_fst, grid_smul_fst, hδ₁_c0, hstep_ax_c0, mul_zero, add_zero]
    have h2α₀_ne : 2 * α₀ ≠ 0 := mul_ne_zero (zmod_two_ne_zero hp3) hα₀
    have hδ₀_ne_u1 : δ₀ ≠ u1 := fun h ↦ by rw [← h, hδ₀_c0] at hu1_c0; exact h2α₀_ne hu1_c0
    have hm' :
        [(u1, ⟨m_last, Nat.lt_of_succ_lt hm_last⟩), (u1, ⟨m_last + 1, hm_last⟩)] <:+: H' := by
      simpa using hshift_pres (by omega : 0 < p) (Or.inl hδ₀_ne_u1.symm) hm
    have hsafe' : ∀ δ' ∈ safeOffs', ∀ c' : Fin L,
        [(δ', ⟨mEdge c', Nat.lt_of_succ_lt (hmEdge_spec c').1⟩),
          (δ', ⟨mEdge c' + 1, (hmEdge_spec c').1⟩)] <:+: H' := by
      rintro _ hδ' c'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hδ'
      rw [List.mem_range] at hq
      exact hshift_pres (by omega) (Or.inl hδ₀_ne_δ₁.symm) (hsafe δ₁ hδ₁_in c')
    have hnot_safe' : ∀ v ∈ vecs, v ∉ (δ₀ :: δ₁ :: rest_safe) → v ∉ safeOffs' :=
      fun v hv_in hns ↦ not_mem_threeOffs_of_ne hp hp3 (hvs v hv_in) (hvs δ₁ hδ₁_mem)
        hax_val hax_not_done hα_ne rfl fun h ↦ hns (h ▸ hδ₁_in)
    have hj' : ∀ ax' ∈ ax :: done, ∃ p1 p2 : LiftState p L r,
        [p1, p2] <:+: H' ∧ p1.1 ∈ vecs_step ∧ p1.1 ≠ u1 ∧ p1.1 ∉ safeOffs' ∧
        p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
        ∃ hj : ax'.1 * L + ax'.2.1 < p * L,
          liftAdj X p1 p2 ∧
          evalLiftState X p1 ⟨ax'.1 * L + ax'.2.1, hj⟩ ≠
            evalLiftState X p2 ⟨ax'.1 * L + ax'.2.1, hj⟩ := by
      intro ax' hax'
      rcases List.mem_cons.mp hax' with rfl | hdone
      · have hδ₀_ns : δ₀ ∉ safeOffs' := not_mem_threeOffs_of_ne hp hp3 (hvs δ₀ hδ₀_mem)
          (hvs δ₁ hδ₁_mem) hax_val hax_not_done hα_ne rfl hδ₀_ne_δ₁
        exact ⟨_, _, hjmp_inf, by simpa using mem_extendVecs hδ₀_mem (by omega : 0 < p),
          hδ₀_ne_u1, hδ₀_ns, hm_c.2.1, hm_c.2.2.1, hj_ax, hjmp_adj, hjmp_diff⟩
      · obtain ⟨p1, p2, hin, hpv, hpu, hpsafe, hpa, hpa1, hjx⟩ := hj ax' hdone
        exact ⟨p1, p2, hpair_pres hin (fun h ↦ hpsafe (h ▸ hδ₀_in)),
          by simpa using mem_extendVecs hpv (by omega : 0 < p),
          hpu, hnot_safe' p1.1 hpv hpsafe, hpa, hpa1, hjx⟩
    obtain ⟨vecs', H'', hu1', hvn', hvl', hvs', hhe'', hv'', hperm'', h0'', huv'', hm'', hj'',
        hsafe''⟩ :=
      ih (ax :: done) vecs_step safeOffs' H' htl_val htl_nd htl_disj hvs_nd hvs_len hvs_span
        hu1_step hsn' hsl' hss' hhe' hv' hperm' h0' huv' hm' hsafe' hj'
    refine ⟨vecs', H'', hu1', hvn', ?_, ?_, hhe'', hv'', hperm'', h0'', huv'', hm'', ?_, hsafe''⟩
    · rw [List.length_cons] at hvl' ⊢; convert hvl' using 2; omega
    · intro v hv_in
      refine inSpan_mono (fun x hx ↦ ?_) (hvs' v hv_in)
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    · rintro x (hx_mem | hx_done)
      · rcases List.mem_cons.mp hx_mem with rfl | hx_tl
        · exact hj'' x (Or.inr List.mem_cons_self)
        · exact hj'' x (Or.inl hx_tl)
      · exact hj'' x (Or.inr (List.mem_cons_of_mem ax hx_done))

/-- Assemble the codimension-two zero-slice Hamiltonian cycle `H` over `W_vecs` covering every
valid Newton coordinate axis `(k₀, c)` except `(1, L - 1)` and providing last-block interior
edges across every coordinate `c : Fin L`. -/
theorem exists_zeroSlice_cycle {p L r a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hL4 : 4 ≤ L)
    (ha : a + 2 < r) {X : Fin r → Fin L → ZMod p} {step : ZMod p}
    (hstep : ∀ i : Fin r, hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) = 1)
    (hX0 : X ⟨0, by omega⟩ = 0)
    (hXlast : ∀ c : Fin L, X ⟨r - 1, by omega⟩ c =
      if c.1 = L - 1 then ((p - 1 : ℕ) : ZMod p) else 0)
    (ha1 : ∀ c : Fin L, X ⟨a + 1, by omega⟩ c =
      X ⟨a, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (ha2 : ∀ c : Fin L, X ⟨a + 2, ha⟩ c =
      X ⟨a + 1, by omega⟩ c + if c.1 = L - 1 then step else 0)
    (hcov : ∀ c : Fin L, ∃ (m : ℕ) (hm : m + 1 < r),
      m ≠ a ∧ m ≠ a + 1 ∧ X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c) :
    let lastC : Fin L := ⟨L - 1, Nat.sub_lt (lt_of_lt_of_le (by decide) hL4) Nat.one_pos⟩
    let c0 : Fin L := ⟨0, lt_of_lt_of_le (by decide) hL4⟩
    ∃ (m_last : ℕ) (hm_last : m_last + 1 < r),
      m_last ≠ a ∧ m_last ≠ a + 1 ∧
      let β : ZMod p := X ⟨m_last + 1, hm_last⟩ lastC - X ⟨m_last, Nat.lt_of_succ_lt hm_last⟩ lastC
      β ≠ 0 ∧
      ∃ (u1 : Grid p L) (W_vecs : List (Grid p L)) (H : List (LiftState p L r)),
        u1 ∈ W_vecs ∧
        u1.1 c0 = 0 ∧
        W_vecs.Nodup ∧
        W_vecs.length = p ^ ((L - 1) + ((p - 2) * L - 1)) ∧
        (∀ v ∈ W_vecs, v.1 lastC = 0 ∧ v.2 ⟨0, by omega⟩ lastC = 0) ∧
        (∃ hne : H ≠ [],
          H.head hne = (0, ⟨0, by omega⟩) ∧
          H.getLast hne = (0, ⟨r - 1, Nat.sub_lt (by omega : 0 < r) Nat.one_pos⟩)) ∧
        IsValidCycle (liftAdj X) H ∧
        H.Perm (W_vecs.map baseCycle).flatten ∧
        [(0, ⟨a, by omega⟩), (0, ⟨a + 1, by omega⟩), (0, ⟨a + 2, ha⟩)] <:+: H ∧
        (∀ u ∈ W_vecs,
          [(u, ⟨a, by omega⟩), (u, ⟨a + 1, by omega⟩), (u, ⟨a + 2, ha⟩)] <:+: H) ∧
        [(u1, ⟨m_last, Nat.lt_of_succ_lt hm_last⟩), (u1, ⟨m_last + 1, hm_last⟩)] <:+: H ∧
        (∀ (k₀ : ℕ) (c : Fin L), isValidAxis p L (k₀, c) → (k₀, c) ≠ (1, lastC) →
          ∃ p1 p2 : LiftState p L r,
            [p1, p2] <:+: H ∧ p1.1 ∈ W_vecs ∧ p1.1 ≠ u1 ∧
            p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
            ∃ hj : k₀ * L + c.1 < p * L,
              liftAdj X p1 p2 ∧
              evalLiftState X p1 ⟨k₀ * L + c.1, hj⟩ ≠
                evalLiftState X p2 ⟨k₀ * L + c.1, hj⟩) ∧
        (∀ c : Fin L, ∃ (m : ℕ) (hm : m + 1 < r) (δ : Grid p L),
          δ ∈ W_vecs ∧ δ ≠ 0 ∧ m ≠ a ∧ m ≠ a + 1 ∧
          [(δ, ⟨m, Nat.lt_of_succ_lt hm⟩), (δ, ⟨m + 1, hm⟩)] <:+: H ∧
          X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hL : 0 < L := by omega
  have hr_pos : 0 < r := by omega
  let lastC : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let c0 : Fin L := ⟨0, hL⟩
  let c1 : Fin L := ⟨1, by omega⟩
  have hc0_ne_c1 : c0 ≠ c1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  obtain ⟨m0₁, m0₂, hm0₁, hm0₂, hm0_ne, hm0₁_a, hm0₁_a1, hm0₂_a, hm0₂_a1, hX_m0₁, hX_m0₂⟩ :=
    two_interior_edges_of_lt_last ha hX0 hXlast ha1 ha2 hcov (c := c0) (by dsimp [c0]; omega)
  let mEdge : Fin L → ℕ := fun c ↦ if c = c0 then m0₂ else (hcov c).choose
  have hmEdge_spec : ∀ c : Fin L, ∃ hm : mEdge c + 1 < r,
      mEdge c ≠ a ∧ mEdge c ≠ a + 1 ∧
      X ⟨mEdge c, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨mEdge c + 1, hm⟩ c := fun c ↦ by
    dsimp [mEdge]; split_ifs with hc
    · subst hc; exact ⟨hm0₂, hm0₂_a, hm0₂_a1, hX_m0₂⟩
    · exact (hcov c).choose_spec
  let m_last := mEdge lastC
  have hm_last_spec := hmEdge_spec lastC
  let β : ZMod p :=
    X ⟨m_last + 1, hm_last_spec.1⟩ lastC - X ⟨m_last, Nat.lt_of_succ_lt hm_last_spec.1⟩ lastC
  have hβ_ne : β ≠ 0 := sub_ne_zero.mpr hm_last_spec.2.2.2.symm
  have hm0₁_ne_edge : ∀ c : Fin L, m0₁ ≠ mEdge c := by
    intro c
    by_cases hc : c = c0
    · subst hc; simpa [mEdge] using hm0_ne
    · exact hm_unique_coord hr_pos hstep hm0₁ (hmEdge_spec c).1 (Ne.symm hc) hX_m0₁
        (hmEdge_spec c).2.2.2
  let ax₀ : ℕ × Fin L := (0, c0)
  have hax₀_val : isValidAxis p L ax₀ := by
    rw [isValidAxis_def]; exact Or.inl ⟨rfl, by dsimp [ax₀, c0]; omega⟩
  have h0_hne : baseCycle (p := p) (L := L) (r := r) 0 ≠ [] := by
    intro h; have hlen := congrArg List.length h; rw [baseCycle_length, List.length_nil] at hlen
    omega
  have h0_he : ∃ hne : baseCycle (p := p) (L := L) (r := r) 0 ≠ [],
      (baseCycle (r := r) 0).head hne = (0, ⟨0, hr_pos⟩) ∧
      (baseCycle (r := r) 0).getLast hne = (0, ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) :=
    ⟨h0_hne, baseCycle_head hr_pos 0 h0_hne, baseCycle_getLast hr_pos 0 h0_hne⟩
  obtain ⟨hα₀_ne, H₁, hvecs₁_nd, hvecs₁_len, hvecs₁_span, hhe₁, hv₁, hH₁_perm, hH₁_trip,
      hH₁_pairs, hH₁_shift, -, hj_ax₀, hjmp₁_inf, hjmp₁_adj, hjmp₁_diff⟩ :=
    mergeAxis (done := []) hp hp3 hL hr_pos ha hstep hm0₁ hm0₁_a hm0₁_a1 hX_m0₁ hax₀_val
      List.not_mem_nil (List.nodup_singleton _) (by simp)
      (fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact zero_inSpan [])
      h0_he (baseCycle_valid hp3 hL hr_pos hstep 0) (by simp) (baseCycle_triple 0 ha)
      (fun u hu ↦ by rcases List.mem_singleton.mp hu with rfl; exact baseCycle_triple 0 ha)
      (0 : Grid p L) (baseCycle_pair 0 hm0₁)
  set α₀ : ZMod p := X ⟨m0₁ + 1, hm0₁⟩ c0 - X ⟨m0₁, Nat.lt_of_succ_lt hm0₁⟩ c0
  set step₀ : Grid p L := α₀ • evalAxis ax₀
  set vecs₁ := extendVecs [(0 : Grid p L)] step₀
  have hstep₀_c0 : step₀.1 c0 = α₀ := by
    dsimp [step₀, ax₀]
    rw [evalAxis_def, newtonVec_fst, newtonBlockZ_zero]
    simp
  have hvecs₁_decomp : ∀ u ∈ vecs₁, ∃ q < p, u = (q : ZMod p) • step₀ := fun u hu ↦ by
    obtain ⟨q, hq, w, hw, rfl⟩ := mem_extendVecs_decomp hu
    rcases List.mem_singleton.mp hw with rfl
    exact ⟨q, hq, zero_add _⟩
  have h0_mem₁ : (0 : Grid p L) ∈ vecs₁ := by
    simpa [vecs₁] using mem_extendVecs (vecs := [(0 : Grid p L)]) (step := step₀) (v := 0)
      (List.mem_singleton.mpr rfl) (by omega : 0 < p)
  have hstep₀_mem₁ : step₀ ∈ vecs₁ := by
    simpa [vecs₁] using mem_extendVecs (vecs := [(0 : Grid p L)]) (step := step₀) (v := 0)
      (List.mem_singleton.mpr rfl) (by omega : 1 < p)
  have h2step₀_mem₁ : (2 : ZMod p) • step₀ ∈ vecs₁ := by
    simpa [vecs₁] using mem_extendVecs (vecs := [(0 : Grid p L)]) (step := step₀) (v := 0)
      (List.mem_singleton.mpr rfl) (by omega : 2 < p)
  have hH₁_medge : ∀ u ∈ vecs₁, ∀ c : Fin L,
      [(u, ⟨mEdge c, Nat.lt_of_succ_lt (hmEdge_spec c).1⟩),
        (u, ⟨mEdge c + 1, (hmEdge_spec c).1⟩)] <:+: H₁ := by
    intro u hu c
    obtain ⟨q, hq, rfl⟩ := hvecs₁_decomp u hu
    simpa using hH₁_shift hq (Or.inr (hm0₁_ne_edge c).symm)
      (baseCycle_pair 0 (hmEdge_spec c).1)
  let ax₁ : ℕ × Fin L := (0, c1)
  have hax₁_val : isValidAxis p L ax₁ := by
    rw [isValidAxis_def]; exact Or.inl ⟨rfl, by dsimp [ax₁, c1]; omega⟩
  have hax₁_not_done : ax₁ ∉ [ax₀] := by
    simp only [List.mem_singleton, ax₁, ax₀]
    intro h; exact hc0_ne_c1 (congrArg Prod.snd h).symm
  have hm_c1 := hmEdge_spec c1
  obtain ⟨hα₁_ne, H₂, hvecs₂_nd, hvecs₂_len, hvecs₂_span, hhe₂, hv₂, hH₂_perm, hH₂_trip,
      hH₂_pairs, hH₂_shift, hH₂_pair_pres, hj_ax₁, hjmp₂_inf, hjmp₂_adj, hjmp₂_diff⟩ :=
    mergeAxis hp hp3 hL hr_pos ha hstep hm_c1.1 hm_c1.2.1 hm_c1.2.2.1 hm_c1.2.2.2
      hax₁_val hax₁_not_done hvecs₁_nd hvecs₁_len hvecs₁_span hhe₁ hv₁ hH₁_perm hH₁_trip
      hH₁_pairs step₀ (hH₁_medge step₀ hstep₀_mem₁ c1)
  set α₁ : ZMod p := X ⟨mEdge c1 + 1, hm_c1.1⟩ c1 - X ⟨mEdge c1, Nat.lt_of_succ_lt hm_c1.1⟩ c1
  set step₁ : Grid p L := α₁ • evalAxis ax₁
  set vecs₂ := extendVecs vecs₁ step₁
  have hstep₁_c0 : step₁.1 c0 = 0 := by
    dsimp [step₁, ax₁]
    rw [evalAxis_def, newtonVec_fst, newtonBlockZ_zero]
    simp [hc0_ne_c1]
  have hstep₁_c1 : step₁.1 c1 = α₁ := by
    dsimp [step₁, ax₁]
    rw [evalAxis_def, newtonVec_fst, newtonBlockZ_zero]
    simp
  let u1 : Grid p L := step₁
  have hu1_mem₂ : u1 ∈ vecs₂ := by
    simpa [u1, vecs₂] using mem_extendVecs (vecs := vecs₁) (step := step₁) h0_mem₁
      (by omega : 1 < p)
  have hu1_c0 : u1.1 c0 = 0 := hstep₁_c0
  let safeOffs₂ : List (Grid p L) := threeOffs ((2 : ZMod p) • step₀) step₁
  have hsn₂ : safeOffs₂.Nodup :=
    threeOffs_nodup hp hp3 (hvecs₁_span _ h2step₀_mem₁) hax₁_val hax₁_not_done hα₁_ne rfl
  have hsl₂ : safeOffs₂.length = 3 := by simp [safeOffs₂, threeOffs]
  have hss₂ : ∀ δ ∈ safeOffs₂, δ ∈ vecs₂ ∧ δ.1 c0 = 2 * α₀ := by
    rintro _ hδ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hδ
    rw [List.mem_range] at hq
    refine ⟨mem_extendVecs h2step₀_mem₁ (by omega), ?_⟩
    rw [grid_add_fst, grid_smul_fst, hstep₀_c0, grid_smul_fst, hstep₁_c0, mul_zero, add_zero]
  have h0_ne_step₀ : (0 : Grid p L) ≠ step₀ := fun h ↦ by
    have hc := congrArg (fun g : Grid p L ↦ g.1 c0) h
    change 0 = step₀.1 c0 at hc
    rw [hstep₀_c0] at hc; exact hα₀_ne hc.symm
  have h2step₀_ne_step₀ : (2 : ZMod p) • step₀ ≠ step₀ := fun h ↦ by
    have hc0 := congrArg (fun g : Grid p L ↦ g.1 c0) h
    rw [grid_smul_fst, hstep₀_c0] at hc0
    have h21 : (2 : ZMod p) = 1 := by
      calc (2 : ZMod p) = (2 * α₀) * α₀⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hα₀_ne, mul_one]
        _ = α₀ * α₀⁻¹ := by rw [hc0]
        _ = 1 := mul_inv_cancel₀ hα₀_ne
    exact zmod_one_ne_two hp3 h21.symm
  have hH₂_mlast :
      [(u1, ⟨m_last, Nat.lt_of_succ_lt hm_last_spec.1⟩), (u1, ⟨m_last + 1, hm_last_spec.1⟩)] <:+:
        H₂ := by
    simpa [u1] using hH₂_shift (by omega : 1 < p) (Or.inl h0_ne_step₀)
      (hH₁_medge 0 h0_mem₁ lastC)
  have hH₂_safe : ∀ δ ∈ safeOffs₂, ∀ c : Fin L,
      [(δ, ⟨mEdge c, Nat.lt_of_succ_lt (hmEdge_spec c).1⟩),
        (δ, ⟨mEdge c + 1, (hmEdge_spec c).1⟩)] <:+: H₂ := by
    rintro _ hδ c
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hδ
    rw [List.mem_range] at hq
    exact hH₂_shift (by omega) (Or.inl h2step₀_ne_step₀) (hH₁_medge (2 • step₀) h2step₀_mem₁ c)
  have hH₂_done : ∀ ax ∈ [ax₁, ax₀], ∃ p1 p2 : LiftState p L r,
      [p1, p2] <:+: H₂ ∧ p1.1 ∈ vecs₂ ∧ p1.1 ≠ u1 ∧ p1.1 ∉ safeOffs₂ ∧
      p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
      ∃ hj : ax.1 * L + ax.2.1 < p * L,
        liftAdj X p1 p2 ∧
        evalLiftState X p1 ⟨ax.1 * L + ax.2.1, hj⟩ ≠
          evalLiftState X p2 ⟨ax.1 * L + ax.2.1, hj⟩ := by
    intro ax hax
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · have hstep₀_ne_u1 : step₀ ≠ u1 := fun h ↦ by
        have := congrArg (fun g : Grid p L ↦ g.1 c0) h
        rw [hstep₀_c0, hu1_c0] at this; exact hα₀_ne this
      have hstep₀_ns : step₀ ∉ safeOffs₂ := fun hmem ↦ by
        have hc0 := (hss₂ step₀ hmem).2
        rw [hstep₀_c0] at hc0
        have h12 : (1 : ZMod p) = 2 := by
          calc (1 : ZMod p) = α₀ * α₀⁻¹ := (mul_inv_cancel₀ hα₀_ne).symm
            _ = (2 * α₀) * α₀⁻¹ := by rw [← hc0]
            _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hα₀_ne, mul_one]
        exact zmod_one_ne_two hp3 h12
      exact ⟨_, _, hjmp₂_inf, by simpa [vecs₂] using mem_extendVecs hstep₀_mem₁ (by omega : 0 < p),
        hstep₀_ne_u1, hstep₀_ns, hm_c1.2.1, hm_c1.2.2.1, hj_ax₁, hjmp₂_adj, hjmp₂_diff⟩
    · have h0_ne_u1 : (0 : Grid p L) ≠ u1 := fun h ↦ by
        have hc1 := congrArg (fun g : Grid p L ↦ g.1 c1) h
        change 0 = step₁.1 c1 at hc1
        rw [hstep₁_c1] at hc1; exact hα₁_ne hc1.symm
      have h0_ns : (0 : Grid p L) ∉ safeOffs₂ := fun hmem ↦ by
        have hc0 := (hss₂ 0 hmem).2
        exact mul_ne_zero (zmod_two_ne_zero hp3) hα₀_ne (by simpa using hc0.symm)
      exact ⟨_, _, hH₂_pair_pres hjmp₁_inf h0_ne_step₀,
        by simpa [vecs₂] using mem_extendVecs h0_mem₁ (by omega : 0 < p),
        h0_ne_u1, h0_ns, hm0₁_a, hm0₁_a1, hj_ax₀, hjmp₁_adj, hjmp₁_diff⟩
  let restAxes : List (ℕ × Fin L) :=
    (((List.finRange (L - 1)).filter fun c ↦ 2 ≤ c.1).map
        fun c ↦ (0, ⟨c.1, Nat.lt_of_lt_of_le c.2 (Nat.sub_le L 1)⟩)) ++
      (((List.finRange (p - 2) ×ˢ List.finRange L).erase
        (⟨0, by omega⟩, lastC)).map fun q ↦ (q.1.1 + 1, q.2))
  have hrest_val : ∀ ax ∈ restAxes, isValidAxis p L ax ∧ (ax.1 = 0 → ax.2 ≠ c0) := by
    intro ax hax
    simp only [restAxes, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hax
    rcases hax with ⟨c, hc2, rfl⟩ | ⟨q, _, rfl⟩
    · refine ⟨by rw [isValidAxis_def]; exact Or.inl ⟨rfl, c.2⟩, fun _ heq ↦ ?_⟩
      have := congrArg Fin.val heq; dsimp [c0] at this; omega
    · refine ⟨by rw [isValidAxis_def]; exact Or.inr ⟨by omega, by omega⟩, fun h ↦ by omega⟩
  have hrest_nd : restAxes.Nodup := by
    have hnd1 : (((List.finRange (L - 1)).filter fun c ↦ 2 ≤ c.1).map
        fun c ↦ (0, (⟨c.1, Nat.lt_of_lt_of_le c.2 (Nat.sub_le L 1)⟩ : Fin L))).Nodup :=
      (List.nodup_finRange (L - 1)).filter _ |>.map
        (fun _ _ h ↦ Fin.ext (congrArg (Fin.val ∘ Prod.snd) h))
    have hnd2 : (((List.finRange (p - 2) ×ˢ List.finRange L).erase
        (⟨0, by omega⟩, lastC)).map fun q ↦ (q.1.1 + 1, q.2)).Nodup :=
      ((List.nodup_finRange (p - 2)).product (List.nodup_finRange L)).erase _ |>.map
        (fun _ _ h ↦ Prod.ext
          (Fin.ext (Nat.succ.inj (congrArg (Prod.fst : ℕ × Fin L → ℕ) h)))
          (congrArg (Prod.snd : ℕ × Fin L → Fin L) h))
    refine hnd1.append hnd2 fun x hx₁ hx₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, hq⟩ := List.mem_map.mp hx₂
    exact Nat.succ_ne_zero _ (congrArg (Prod.fst : ℕ × Fin L → ℕ) hq)
  have hrest_disj : ∀ ax ∈ restAxes, ax ∉ [ax₁, ax₀] := by
    intro ax hax hmem
    simp only [restAxes, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hax
    simp only [List.mem_cons, List.not_mem_nil, or_false, ax₁, ax₀] at hmem
    rcases hax with ⟨c, _, rfl⟩ | ⟨q, _, rfl⟩
    · rcases hmem with h | h <;>
        have hf := congrArg Fin.val (congrArg (Prod.snd : ℕ × Fin L → Fin L) h) <;>
        dsimp [c0, c1] at hf <;> omega
    · rcases hmem with h | h <;> have hf := congrArg (Prod.fst : ℕ × Fin L → ℕ) h <;> omega
  obtain ⟨W_vecs, H, hu1_W, hW_nd, hW_len, hW_span, hH_he, hH_val, hH_perm, hH_trip, hH_pairs,
      hH_mlast, hH_cov, hH_safe⟩ :=
    fold_restAxes hp hp3 hL hr_pos ha hstep c0 α₀ hα₀_ne u1 hu1_c0 m_last hm_last_spec.1
      mEdge hmEdge_spec restAxes [ax₁, ax₀] vecs₂ safeOffs₂ H₂ hrest_val hrest_nd hrest_disj
      hvecs₂_nd hvecs₂_len hvecs₂_span hu1_mem₂ hsn₂ hsl₂ hss₂ hhe₂ hv₂ hH₂_perm hH₂_trip
      hH₂_pairs hH₂_mlast hH₂_safe hH₂_done
  have hall_len : ([ax₁, ax₀].length + restAxes.length) = (L - 1) + ((p - 2) * L - 1) := by
    let p₁ := (List.finRange (L - 1)).filter fun c ↦ 2 ≤ c.1
    have hp₁_perm : (List.finRange (L - 1)).Perm (⟨0, by omega⟩ :: ⟨1, by omega⟩ :: p₁) := by
      have hnd_r : (⟨0, by omega⟩ :: ⟨1, by omega⟩ :: p₁).Nodup := by
        simp only [p₁, List.nodup_cons, List.mem_cons, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, not_or]
        refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; omega, fun h ↦ by omega⟩,
          fun h ↦ by omega, (List.nodup_finRange _).filter _⟩
      rw [List.perm_ext_iff_of_nodup (List.nodup_finRange (L - 1)) hnd_r]
      intro c
      simp only [p₁, List.mem_finRange, List.mem_cons, List.mem_filter, true_and,
        decide_eq_true_eq, true_iff]
      by_cases h0 : c.1 = 0
      · left; exact Fin.ext h0
      · by_cases h1 : c.1 = 1
        · right; left; exact Fin.ext h1
        · right; right; exact by omega
    have hlen1 : 2 + p₁.length = L - 1 := by
      have := hp₁_perm.length_eq
      rw [List.length_finRange, List.length_cons, List.length_cons] at this
      omega
    have hlen2 : (((List.finRange (p - 2) ×ˢ List.finRange L).erase
        (⟨0, by omega⟩, lastC)).map fun q ↦ (q.1.1 + 1, q.2)).length = (p - 2) * L - 1 := by
      rw [List.length_map, List.length_erase_of_mem (list_mem_finRange_prod _),
        List.length_product, List.length_finRange, List.length_finRange]
    change 2 + restAxes.length = (L - 1) + ((p - 2) * L - 1)
    dsimp [restAxes]
    rw [List.length_append, hlen2, List.length_map]
    dsimp only [p₁] at hlen1
    omega
  have h1last_not_mem : ((1, lastC) : ℕ × Fin L) ∉ restAxes ++ [ax₁, ax₀] := by
    simp only [restAxes, ax₁, ax₀, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((⟨c, _, h⟩ | ⟨q, hq, h⟩) | h | h)
    · exact absurd (congrArg (Prod.fst : ℕ × Fin L → ℕ) h) (by omega)
    · have hq0 : q = (⟨0, by omega⟩, lastC) :=
        Prod.ext (Fin.ext (Nat.succ.inj (congrArg (Prod.fst : ℕ × Fin L → ℕ) h)))
          (congrArg (Prod.snd : ℕ × Fin L → Fin L) h)
      subst hq0
      exact ((List.nodup_finRange (p - 2)).product (List.nodup_finRange L)).not_mem_erase hq
    · exact absurd (congrArg (Prod.fst : ℕ × Fin L → ℕ) h) (by omega)
    · exact absurd (congrArg (Prod.fst : ℕ × Fin L → ℕ) h) (by omega)
  have hW_slice : ∀ v ∈ W_vecs, v.1 lastC = 0 ∧ v.2 ⟨0, by omega⟩ lastC = 0 := by
    intro v hv
    have hsp := hW_span v hv
    rw [inSpan_def] at hsp
    obtain ⟨a', b', rfl, hz⟩ := hsp
    refine ⟨evalFull_fst_last hL a' b', ?_⟩
    rw [evalFull_snd_zero_last hp3 hL a' b']
    have hcoord := hz (1, lastC) (by rw [isValidAxis_def]; exact Or.inr ⟨le_rfl, by omega⟩)
      h1last_not_mem
    rw [evalCoord_def] at hcoord
    simpa [show (0 : ℕ) < p - 2 by omega] using hcoord
  have hcov_all : ∀ (k₀ : ℕ) (c : Fin L), isValidAxis p L (k₀, c) → (k₀, c) ≠ (1, lastC) →
      ∃ p1 p2 : LiftState p L r,
        [p1, p2] <:+: H ∧ p1.1 ∈ W_vecs ∧ p1.1 ≠ u1 ∧ p1.2.1 ≠ a ∧ p1.2.1 ≠ a + 1 ∧
        ∃ hj : k₀ * L + c.1 < p * L,
          liftAdj X p1 p2 ∧
          evalLiftState X p1 ⟨k₀ * L + c.1, hj⟩ ≠ evalLiftState X p2 ⟨k₀ * L + c.1, hj⟩ := by
    intro k₀ c hval hne
    refine hH_cov (k₀, c) ?_
    rw [isValidAxis_def] at hval
    rcases hval with ⟨rfl, hc⟩ | ⟨hk1, hk2⟩
    · by_cases hc0 : c.1 = 0
      · have hceq : c = c0 := Fin.ext (by dsimp [c0]; exact hc0)
        exact Or.inr (by simp [ax₀, hceq])
      · by_cases hc1 : c.1 = 1
        · have hceq : c = c1 := Fin.ext (by dsimp [c1]; exact hc1)
          exact Or.inr (by simp [ax₁, hceq])
        · refine Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ?_)))
          refine ⟨⟨c.1, hc⟩, List.mem_filter.mpr ⟨List.mem_finRange _,
            by simp only [decide_eq_true_eq]; omega⟩, ?_⟩
          exact Prod.ext rfl (Fin.ext rfl)
    · refine Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ?_)))
      refine ⟨(⟨k₀ - 1, by omega⟩, c), ?_, Prod.ext (by dsimp; omega) rfl⟩
      have hne' : ((⟨k₀ - 1, by omega⟩, c) : Fin (p - 2) × Fin L) ≠ (⟨0, by omega⟩, lastC) := by
        intro h; apply hne
        have hk := congrArg Fin.val (congrArg (Prod.fst : Fin (p - 2) × Fin L → Fin (p - 2)) h)
        dsimp at hk
        exact Prod.ext (by omega) (congrArg (Prod.snd : Fin (p - 2) × Fin L → Fin L) h)
      exact (List.mem_erase_of_ne hne').mpr (list_mem_finRange_prod _)
  obtain ⟨δ₀, hδ₀_W, hδ₀_ne0, hδ₀_safe⟩ := hH_safe
  have hlast_block : ∀ c : Fin L, ∃ (m : ℕ) (hm : m + 1 < r) (δ : Grid p L),
      δ ∈ W_vecs ∧ δ ≠ 0 ∧ m ≠ a ∧ m ≠ a + 1 ∧
      [(δ, ⟨m, Nat.lt_of_succ_lt hm⟩), (δ, ⟨m + 1, hm⟩)] <:+: H ∧
      X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c := fun c ↦
    ⟨mEdge c, (hmEdge_spec c).1, δ₀, hδ₀_W, hδ₀_ne0,
      (hmEdge_spec c).2.1, (hmEdge_spec c).2.2.1, hδ₀_safe c, (hmEdge_spec c).2.2.2⟩
  exact ⟨m_last, hm_last_spec.1, hm_last_spec.2.1, hm_last_spec.2.2.1, hβ_ne,
    u1, W_vecs, H, hu1_W, hu1_c0, hW_nd, by rwa [← hall_len], hW_slice,
    hH_he, hH_val, hH_perm, hH_trip, hH_pairs, hH_mlast, hcov_all, hlast_block⟩

end ZeroSliceAssembly

end Papers.arxiv_2607_13588
