module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna D'Agostino, Andrea Paradiso,
   "Finite-State Transducers in the Wheeler Setting", arXiv:2606.29405,
   https://arxiv.org/abs/2606.29405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29405.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Infix

/-!
# Choffrut's Syntactic Congruence, Minimal Transducer, and Quotient Transducers

This module formalizes Section 2.1 (`main.tex:160-291`) of
*Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`):

## Main definitions

- `lcpSet`, `leftQuot`, `fHat`: longest common prefix of a nonempty set of words, left word
  quotient `u⁻¹v`, and the longest-common-output-prefix function `f̂(α)` (`main.tex:162-166`).
- `syntacticCongr`, `syntacticCongrSetoid`: Choffrut's syntactic congruence `~_f` on
  `Pref(dom(f))` (`def:synct_congruence`).
- `choffrutTransducer`: Choffrut's canonical transducer `T_f` (`def:Choffrut`).
- `quotientTransducer`: quotient transducer `T_~` induced by a right-invariant equivalence `~`
  refining `~_T` (`main.tex:255-265`).

## Main results

- `syntacticCongr_dom_iff`, `syntacticCongr_exists_suffix`: partial-function domain and suffix
  characterization (`rem:eq_convex`, `main.tex:174-184`).
- `syntacticCongr_right_invariant`: right-invariance of `~_f`.
- `choffrutTransducer_compute`: `T_f` is well-defined and realizes `f` (Lemma, `main.tex:211-235`).
- `fHat_compute_eq_output_append`, `stateEquiv_le_syntacticCongr`: `f̂(α) = ω(s, α) · y_q` and
  `~_T` refines `~_{||T||}` (`main.tex:243-247`, `709-711`).
- `isSubsequential_iff_finite_syntacticQuotient`: a partial function `f` is subsequential iff
  `~_f` has finite index (Corollary, `main.tex:250-251`).
- `quotientTransducer_outFrom`, `quotientTransducer_compute`: `ω_~([α]_~, β) = ω(δ(s, α), β)`
  and `||T_~|| = ||T||` (`lem:sim_quotient`, `main.tex:267-291`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v w

/-! ### Longest Common Prefix and Left Word Quotient -/

/-- Longest common prefix of a set of words `S ⊆ β*` (defined via the maximum common-prefix
length against a witness `w₀ ∈ S`; returns `[]` on `∅`). -/
noncomputable def lcpSet {β : Type v} (S : Set (List β)) : List β := by
  classical
  exact if h : S.Nonempty then
    let w₀ := h.choose
    let F : Finset (Fin (w₀.length + 1)) :=
      Finset.univ.filter fun k ↦ ∀ w ∈ S, w₀.take k.1 <+: w
    have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (w₀.length + 1)) ∈ F := by
      simp [F]
    w₀.take (F.max' ⟨_, h0⟩).1
  else []

/-- Left quotient `u⁻¹v` of words: drops `u.length` symbols from `v` (meaningful when `u <+: v`). -/
def leftQuot {β : Type v} (u v : List β) : List β :=
  v.drop u.length

section LCP

variable {β : Type v}

theorem append_leftQuot {u v : List β} (h : u <+: v) : u ++ leftQuot u v = v := by
  obtain ⟨t, rfl⟩ := h
  simp [leftQuot]

@[simp]
theorem leftQuot_append_left (u v : List β) : leftQuot u (u ++ v) = v := by
  simp [leftQuot]

theorem leftQuot_eq_of_append_eq {u v x : List β} (h : u ++ x = v) : leftQuot u v = x := by
  rw [← h, leftQuot_append_left]

theorem lcpSet_isPrefix {S : Set (List β)} (hS : S.Nonempty) :
    ∀ w ∈ S, lcpSet S <+: w := by
  classical
  simp only [lcpSet, hS, ↓reduceDIte]
  let w₀ := hS.choose
  let F : Finset (Fin (w₀.length + 1)) :=
    Finset.univ.filter fun k ↦ ∀ w ∈ S, w₀.take k.1 <+: w
  have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (w₀.length + 1)) ∈ F := by simp [F]
  exact (Finset.mem_filter.mp (Finset.max'_mem F ⟨_, h0⟩)).2

theorem isPrefix_lcpSet {S : Set (List β)} (hS : S.Nonempty) {u : List β}
    (hu : ∀ w ∈ S, u <+: w) : u <+: lcpSet S := by
  classical
  simp only [lcpSet, hS, ↓reduceDIte]
  let w₀ := hS.choose
  have hw₀ : w₀ ∈ S := hS.choose_spec
  have huw₀ : u <+: w₀ := hu w₀ hw₀
  have hulen : u.length ≤ w₀.length := huw₀.length_le
  have hueq : w₀.take u.length = u := by
    obtain ⟨t, ht⟩ := huw₀
    rw [← ht]
    simp
  let F : Finset (Fin (w₀.length + 1)) :=
    Finset.univ.filter fun k ↦ ∀ w ∈ S, w₀.take k.1 <+: w
  have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (w₀.length + 1)) ∈ F := by simp [F]
  have huF : (⟨u.length, Nat.lt_succ_of_le hulen⟩ : Fin (w₀.length + 1)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hueq]
    exact hu
  have hle : u.length ≤ (F.max' ⟨_, h0⟩).1 := Finset.le_max' F _ huF
  rw [← hueq]
  exact List.take_prefix_take_left hle

theorem lcpSet_eq_iff {S : Set (List β)} (hS : S.Nonempty) {p : List β} :
    lcpSet S = p ↔ (∀ w ∈ S, p <+: w) ∧ ∀ u, (∀ w ∈ S, u <+: w) → u <+: p := by
  constructor
  · rintro rfl
    exact ⟨lcpSet_isPrefix hS, fun _ hu ↦ isPrefix_lcpSet hS hu⟩
  · rintro ⟨hp, hmax⟩
    have h1 : p <+: lcpSet S := isPrefix_lcpSet hS hp
    have h2 : lcpSet S <+: p := hmax (lcpSet S) (lcpSet_isPrefix hS)
    exact List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)

theorem lcpSet_subset {T S : Set (List β)} (hT : T.Nonempty) (hTS : T ⊆ S) :
    lcpSet S <+: lcpSet T :=
  isPrefix_lcpSet hT fun w hw ↦ lcpSet_isPrefix (hT.mono hTS) w (hTS hw)

theorem lcpSet_append_left (u : List β) {S : Set (List β)} (hS : S.Nonempty) :
    lcpSet ((u ++ ·) '' S) = u ++ lcpSet S := by
  rw [lcpSet_eq_iff (hS.image _)]
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    exact (List.prefix_append_right_inj u).mpr (lcpSet_isPrefix hS w hw)
  · intro v hv
    have ⟨w₀, hw₀⟩ := hS
    have hvw₀ : v <+: u ++ w₀ := hv (u ++ w₀) ⟨w₀, hw₀, rfl⟩
    by_cases hlen : v.length ≤ u.length
    · have hvu : v <+: u := (List.isPrefix_append_of_length hlen).mp hvw₀
      exact hvu.trans (List.prefix_append u (lcpSet S))
    · push Not at hlen
      have huv : u <+: v := by
        obtain ⟨t, ht⟩ := hvw₀
        refine ⟨v.drop u.length, ?_⟩
        have htake : v.take u.length = u := by
          have h1 := congr_arg (List.take u.length) ht
          simp only [List.take_append_of_le_length hlen.le, List.take_left] at h1
          exact h1
        conv_rhs => rw [← List.take_append_drop u.length v]
        rw [htake]
      obtain ⟨v', rfl⟩ := huv
      have hv' : ∀ w ∈ S, v' <+: w := fun w hw ↦
        (List.prefix_append_right_inj u).mp (hv (u ++ w) ⟨w, hw, rfl⟩)
      exact (List.prefix_append_right_inj u).mpr (isPrefix_lcpSet hS hv')

end LCP

/-! ### The Longest-Common-Prefix Function `f̂` and Syntactic Congruence `~_f` -/

/-- Set of outputs `{f(u ++ v) | u ++ v ∈ dom(f)}` reachable from prefix `u`. -/
def outSet {α : Type u} {β : Type v} (f : List α → Option (List β)) (u : List α) : Set (List β) :=
  {y | ∃ v, f (u ++ v) = some y}

/-- Function `f̂(α) = ⋀_{αβ ∈ dom(f)} f(αβ)` (`main.tex:164-166`). -/
noncomputable def fHat {α : Type u} {β : Type v} (f : List α → Option (List β))
    (u : List α) : List β :=
  lcpSet (outSet f u)

/-- Definition `def:synct_congruence` (`main.tex:168-172`): Choffrut's syntactic congruence `~_f`,
expressed as equality of partial functions `β ↦ f̂(α)⁻¹ f(αβ)`. -/
def syntacticCongr {α : Type u} {β : Type v} (f : List α → Option (List β))
    (u v : List α) : Prop :=
  ∀ w : List α, (f (u ++ w)).map (leftQuot (fHat f u)) = (f (v ++ w)).map (leftQuot (fHat f v))

section SyntacticCongruence

variable {α : Type u} {β : Type v}

theorem outSet_nonempty_iff {f : List α → Option (List β)} {u : List α} :
    (outSet f u).Nonempty ↔ u ∈ prefSet (partDom f) := by
  rw [mem_prefSet]
  constructor
  · rintro ⟨y, v, hv⟩
    exact ⟨v, mem_partDom.mpr ⟨y, hv⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := mem_partDom.mp hv
    exact ⟨y, v, hy⟩

theorem fHat_isPrefix {f : List α → Option (List β)} {u v : List α} {y : List β}
    (h : f (u ++ v) = some y) : fHat f u <+: y :=
  lcpSet_isPrefix (S := outSet f u) ⟨y, v, h⟩ y ⟨v, h⟩

theorem fHat_isPrefix_self {f : List α → Option (List β)} {u : List α} {y : List β}
    (h : f u = some y) : fHat f u <+: y :=
  fHat_isPrefix (v := []) (by simpa using h)

theorem fHat_isPrefix_append {f : List α → Option (List β)} {u v : List α}
    (h : u ++ v ∈ prefSet (partDom f)) : fHat f u <+: fHat f (u ++ v) := by
  apply lcpSet_subset (outSet_nonempty_iff.mpr h)
  rintro y ⟨w, hw⟩
  exact ⟨v ++ w, by simpa [List.append_assoc] using hw⟩

theorem syntacticCongr_refl (f : List α → Option (List β)) (u : List α) :
    syntacticCongr f u u := fun _ ↦ rfl

theorem syntacticCongr_symm {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) : syntacticCongr f v u := fun w ↦ (h w).symm

theorem syntacticCongr_trans {f : List α → Option (List β)} {u v w : List α}
    (h1 : syntacticCongr f u v) (h2 : syntacticCongr f v w) : syntacticCongr f u w :=
  fun z ↦ (h1 z).trans (h2 z)

/-- Remark `rem:eq_convex` (`main.tex:174-184`, first part): `u ~_f v` implies `u ++ w ∈ dom(f) ↔
v ++ w ∈ dom(f)` for every continuation `w`. -/
theorem syntacticCongr_dom_iff {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) (w : List α) :
    u ++ w ∈ partDom f ↔ v ++ w ∈ partDom f := by
  have hw := congr_arg Option.isSome (h w)
  simp only [Option.isSome_map] at hw
  simp only [mem_partDom, ← Option.isSome_iff_exists, hw]

/-- Remark `rem:eq_convex` (`main.tex:176-183`, second part): if `u ~_f v` and `u ++ w ∈ dom(f)`,
then there exists `x ∈ β*` with `f(u ++ w) = f̂(u) ++ x` and `f(v ++ w) = f̂(v) ++ x`. -/
theorem syntacticCongr_exists_suffix {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) {w : List α} (hw : u ++ w ∈ partDom f) :
    ∃ x : List β, f (u ++ w) = some (fHat f u ++ x) ∧ f (v ++ w) = some (fHat f v ++ x) := by
  obtain ⟨yu, hyu⟩ := mem_partDom.mp hw
  obtain ⟨yv, hyv⟩ := mem_partDom.mp ((syntacticCongr_dom_iff h w).mp hw)
  have heq := h w
  rw [hyu, hyv] at heq
  have hx : leftQuot (fHat f u) yu = leftQuot (fHat f v) yv := Option.some.inj heq
  refine ⟨leftQuot (fHat f u) yu, ?_, ?_⟩
  · rw [append_leftQuot (fHat_isPrefix hyu), hyu]
  · rw [hx, append_leftQuot (fHat_isPrefix hyv), hyv]

theorem syntacticCongr_mem_prefSet_iff {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) (w : List α) :
    u ++ w ∈ prefSet (partDom f) ↔ v ++ w ∈ prefSet (partDom f) := by
  rw [mem_prefSet, mem_prefSet]
  refine exists_congr fun z ↦ ?_
  rw [List.append_assoc, List.append_assoc]
  exact syntacticCongr_dom_iff h (w ++ z)

/-- Well-definedness of `ω_f([α]_f, a) = f̂(α)⁻¹ f̂(αa)` under `~_f`. -/
theorem syntacticCongr_leftQuot_fHat_eq {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) (w : List α) (hw : u ++ w ∈ prefSet (partDom f)) :
    leftQuot (fHat f u) (fHat f (u ++ w)) = leftQuot (fHat f v) (fHat f (v ++ w)) := by
  have hwv : v ++ w ∈ prefSet (partDom f) := (syntacticCongr_mem_prefSet_iff h w).mp hw
  let S : Set (List β) := {x | ∃ z, f (u ++ w ++ z) = some (fHat f u ++ x)}
  have hS_eq_u : outSet f (u ++ w) = (fHat f u ++ ·) '' S := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      have hpref : fHat f u <+: y :=
        fHat_isPrefix (v := w ++ z) (by simpa [List.append_assoc] using hz)
      exact ⟨leftQuot (fHat f u) y, ⟨z, by rwa [append_leftQuot hpref]⟩, append_leftQuot hpref⟩
    · rintro ⟨x, ⟨z, hz⟩, rfl⟩
      exact ⟨z, hz⟩
  have hS_eq_v : outSet f (v ++ w) = (fHat f v ++ ·) '' S := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      have hdom_v : v ++ (w ++ z) ∈ partDom f :=
        mem_partDom.mpr ⟨y, by simpa [List.append_assoc] using hz⟩
      have hdom_u : u ++ (w ++ z) ∈ partDom f := (syntacticCongr_dom_iff h (w ++ z)).mpr hdom_v
      obtain ⟨x, hxu, hxv⟩ := syntacticCongr_exists_suffix h hdom_u
      rw [← List.append_assoc] at hxu hxv
      rw [hz] at hxv
      obtain rfl := Option.some.inj hxv
      exact ⟨x, ⟨z, hxu⟩, rfl⟩
    · rintro ⟨x, ⟨z, hz⟩, rfl⟩
      have hdom_u : u ++ (w ++ z) ∈ partDom f :=
        mem_partDom.mpr ⟨_, by simpa [List.append_assoc] using hz⟩
      obtain ⟨x', hxu, hxv⟩ := syntacticCongr_exists_suffix h hdom_u
      rw [← List.append_assoc] at hxu hxv
      rw [hz] at hxu
      have hxx' : x = x' := List.append_cancel_left (Option.some.inj hxu)
      subst hxx'
      exact ⟨z, hxv⟩
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := outSet_nonempty_iff.mpr hw
    rw [hS_eq_u] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  have hfu : fHat f (u ++ w) = fHat f u ++ lcpSet S := by
    rw [fHat, hS_eq_u, lcpSet_append_left (fHat f u) hSne]
  have hfv : fHat f (v ++ w) = fHat f v ++ lcpSet S := by
    rw [fHat, hS_eq_v, lcpSet_append_left (fHat f v) hSne]
  rw [hfu, hfv, leftQuot_append_left, leftQuot_append_left]

/-- Right-invariance of Choffrut's syntactic congruence `~_f` (`main.tex:219`). -/
theorem syntacticCongr_right_invariant {f : List α → Option (List β)} {u v : List α}
    (h : syntacticCongr f u v) (w : List α) (hw : u ++ w ∈ prefSet (partDom f)) :
    syntacticCongr f (u ++ w) (v ++ w) := by
  have hwv : v ++ w ∈ prefSet (partDom f) := (syntacticCongr_mem_prefSet_iff h w).mp hw
  let q := leftQuot (fHat f u) (fHat f (u ++ w))
  have hqu : fHat f (u ++ w) = fHat f u ++ q := (append_leftQuot (fHat_isPrefix_append hw)).symm
  have hqv : fHat f (v ++ w) = fHat f v ++ q := by
    dsimp only [q]
    rw [syntacticCongr_leftQuot_fHat_eq h w hw]
    exact (append_leftQuot (fHat_isPrefix_append hwv)).symm
  intro z
  have hz_iff : u ++ (w ++ z) ∈ partDom f ↔ v ++ (w ++ z) ∈ partDom f :=
    syntacticCongr_dom_iff h (w ++ z)
  by_cases hdom : u ++ (w ++ z) ∈ partDom f
  · obtain ⟨x, hxu, hxv⟩ := syntacticCongr_exists_suffix h hdom
    rw [← List.append_assoc] at hxu hxv
    have hpu : fHat f (u ++ w) <+: fHat f u ++ x := fHat_isPrefix hxu
    rw [hqu] at hpu
    obtain ⟨x', hx'⟩ := (List.prefix_append_right_inj (fHat f u)).mp hpu
    rw [hxu, hxv, ← hx', hqu, hqv]
    simp only [Option.map_some, ← List.append_assoc, leftQuot_append_left]
  · have hdom_v : v ++ (w ++ z) ∉ partDom f := fun hv ↦ hdom (hz_iff.mpr hv)
    have hfu : f (u ++ w ++ z) = none := by
      cases h1 : f (u ++ w ++ z) with
      | none => rfl
      | some y => exact (hdom (mem_partDom.mpr ⟨y, by simpa [List.append_assoc] using h1⟩)).elim
    have hfv : f (v ++ w ++ z) = none := by
      cases h1 : f (v ++ w ++ z) with
      | none => rfl
      | some y => exact (hdom_v (mem_partDom.mpr ⟨y, by simpa [List.append_assoc] using h1⟩)).elim
    rw [hfu, hfv]
    rfl

/-- Setoid of Choffrut's syntactic congruence `~_f` on `Pref(dom(f))`. -/
def syntacticCongrSetoid (f : List α → Option (List β)) : Setoid (prefSet (partDom f)) where
  r u v := syntacticCongr f u.1 v.1
  iseqv := ⟨fun u ↦ syntacticCongr_refl f u.1,
    fun h ↦ syntacticCongr_symm h,
    fun h1 h2 ↦ syntacticCongr_trans h1 h2⟩

theorem syntacticCongrSetoid_r {f : List α → Option (List β)} {u v : prefSet (partDom f)} :
    (syntacticCongrSetoid f).r u v ↔ syntacticCongr f u.1 v.1 := by
  rfl

/-! ### Choffrut's Canonical Transducer `T_f` (`def:Choffrut`, `main.tex:188-235`) -/

/-- Definition `def:Choffrut` (`main.tex:188-209`): Choffrut's (possibly infinite-state) transducer
`T_f = (Q_f, s_f, δ_f, ω_f, F_f, t_f)`, where `none` represents the fresh initial state `s_f` and
`some [α]_f` represents the syntactic congruence class `[α]_f`. -/
noncomputable def choffrutTransducer (f : List α → Option (List β)) :
    SubsequentialTransducer α β (Option (Quotient (syntacticCongrSetoid f))) where
  start := none
  trans q a := by
    classical
    exact match q with
    | none =>
      if h : [a] ∈ prefSet (partDom f) then
        some (some (Quotient.mk (syntacticCongrSetoid f) ⟨[a], h⟩), fHat f [a])
      else none
    | some c =>
      Quotient.liftOn c
        (fun u ↦
          if h : u.1 ++ [a] ∈ prefSet (partDom f) then
            some (some (Quotient.mk (syntacticCongrSetoid f) ⟨u.1 ++ [a], h⟩),
              leftQuot (fHat f u.1) (fHat f (u.1 ++ [a])))
          else none)
        (fun u v huv ↦ by
          have hiff : u.1 ++ [a] ∈ prefSet (partDom f) ↔ v.1 ++ [a] ∈ prefSet (partDom f) :=
            syntacticCongr_mem_prefSet_iff huv [a]
          by_cases hu : u.1 ++ [a] ∈ prefSet (partDom f)
          · have hv : v.1 ++ [a] ∈ prefSet (partDom f) := hiff.mp hu
            simp only [hu, hv, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
            have hqeq : Quotient.mk (syntacticCongrSetoid f) ⟨u.1 ++ [a], hu⟩ =
                Quotient.mk (syntacticCongrSetoid f) ⟨v.1 ++ [a], hv⟩ :=
              Quotient.sound (s := syntacticCongrSetoid f)
                (syntacticCongr_right_invariant huv [a] hu)
            exact ⟨hqeq, syntacticCongr_leftQuot_fHat_eq huv [a] hu⟩
          · have hv : v.1 ++ [a] ∉ prefSet (partDom f) := fun h ↦ hu (hiff.mpr h)
            simp only [hu, hv, ↓reduceDIte])
  term q :=
    match q with
    | none => f []
    | some c =>
      Quotient.liftOn c
        (fun u ↦ (f u.1).map (leftQuot (fHat f u.1)))
        (fun u v huv ↦ by simpa using huv [])

theorem choffrutTransducer_start (f : List α → Option (List β)) :
    (choffrutTransducer f).start = none := by
  rfl

/-- Characterization of runs of Choffrut's transducer `T_f` from its fresh start state `s_f` on
nonempty input words (`main.tex:221-232`). -/
theorem choffrutTransducer_runFrom_start (f : List α → Option (List β)) {w : List α} (hw : w ≠ []) :
    (choffrutTransducer f).runFrom none w = by
      classical
      exact if h : w ∈ prefSet (partDom f) then
        some (some (Quotient.mk (syntacticCongrSetoid f) ⟨w, h⟩), fHat f w)
      else none := by
  classical
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w a ih =>
    by_cases hw0 : w = []
    · subst hw0
      rw [List.nil_append, SubsequentialTransducer.runFrom_singleton]
      rfl
    · rw [SubsequentialTransducer.runFrom_append, ih hw0]
      by_cases hwp : w ∈ prefSet (partDom f)
      · simp only [hwp, ↓reduceDIte, Option.bind_some, SubsequentialTransducer.runFrom_singleton]
        change ((if h : w ++ [a] ∈ prefSet (partDom f) then
          some (some (Quotient.mk (syntacticCongrSetoid f) ⟨w ++ [a], h⟩),
            leftQuot (fHat f w) (fHat f (w ++ [a])))
          else none).map fun (q'', out₂) ↦ (q'', fHat f w ++ out₂)) = _
        by_cases hwa : w ++ [a] ∈ prefSet (partDom f)
        · simp only [hwa, ↓reduceDIte, Option.map_some, Option.some.injEq, Prod.mk.injEq,
            true_and]
          exact append_leftQuot (fHat_isPrefix_append hwa)
        · simp [hwa]
      · have hwa : w ++ [a] ∉ prefSet (partDom f) := fun h ↦ hwp (prefSet_prefix_closed h)
        simp [hwp, hwa]

/-- Lemma (`main.tex:211-235`): Choffrut's transducer `T_f` is well-defined and realizes `f`. -/
theorem choffrutTransducer_compute (f : List α → Option (List β)) :
    (choffrutTransducer f).compute = f := by
  classical
  funext w
  cases w with
  | nil =>
    rw [SubsequentialTransducer.compute_eq_bind]
    change ((choffrutTransducer f).runFrom none []).bind _ = f []
    rw [SubsequentialTransducer.runFrom_nil]
    cases h : f [] <;> simp [choffrutTransducer, h]
  | cons a w =>
    rw [SubsequentialTransducer.compute_eq_bind]
    change ((choffrutTransducer f).runFrom none (a :: w)).bind _ = f (a :: w)
    rw [choffrutTransducer_runFrom_start f (List.cons_ne_nil a w)]
    by_cases hp : a :: w ∈ prefSet (partDom f)
    · simp only [hp, ↓reduceDIte, Option.bind_some]
      change ((f (a :: w)).map (leftQuot (fHat f (a :: w)))).map
          (fun out₂ ↦ fHat f (a :: w) ++ out₂) = f (a :: w)
      cases hf : f (a :: w) with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.some.injEq]
        exact append_leftQuot (fHat_isPrefix_self hf)
    · simp only [hp, ↓reduceDIte, Option.bind_none]
      cases hf : f (a :: w) with
      | none => rfl
      | some y => exact (hp (subset_prefSet (mem_partDom.mpr ⟨y, hf⟩))).elim

/-! ### Relationship Between `~_T` and `~_f`, and Choffrut's Corollary (`main.tex:237-251`) -/

/-- Set of suffix outputs produced from state `q` along accepting paths:
`{ω(q, γ) · t(δ(q, γ)) | δ(q, γ) ∈ F}`. -/
def stateSuffixOutSet {Q : Type w} (T : SubsequentialTransducer α β Q) (q : Q) : Set (List β) :=
  {y | ∃ (v : List α) (r : Q) (out₁ out₂ : List β),
    T.runFrom q v = some (r, out₁) ∧ T.term r = some out₂ ∧ y = out₁ ++ out₂}

/-- Longest common suffix output `y_q = ⋀_{δ(q, γ) ∈ F} ω(q, γ) t(δ(q, γ))` depending only on `q`
(`rem:eq_convex`, `main.tex:709-711`). -/
noncomputable def stateLcp {Q : Type w} (T : SubsequentialTransducer α β Q) (q : Q) : List β :=
  lcpSet (stateSuffixOutSet T q)

/-- Remark `rem:eq_convex` (`main.tex:709-711`): for every `u ∈ Pref(dom(||T||))` reaching state
`q` with output `out`, we have `f̂(u) = out ++ y_q`, where `y_q` depends only on `q`. -/
theorem fHat_compute_eq_output_append {Q : Type w} (T : SubsequentialTransducer α β Q)
    {u : List α} {q : Q} {out : List β}
    (hrun : T.runFrom T.start u = some (q, out))
    (hu : u ∈ prefSet (partDom T.compute)) :
    fHat T.compute u = out ++ stateLcp T q := by
  have hout_eq : outSet T.compute u = (out ++ ·) '' stateSuffixOutSet T q := by
    ext y
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨r, out₁, out₂, hrunuv, htr, rfl⟩ := T.compute_eq_some_iff.mp hv
      rw [T.runFrom_append, hrun, Option.bind_some] at hrunuv
      obtain ⟨⟨r', outv⟩, hrunv, hpair⟩ := Option.map_eq_some_iff.mp hrunuv
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨outv ++ out₂, ⟨v, r', outv, out₂, hrunv, htr, rfl⟩, (List.append_assoc _ _ _).symm⟩
    · rintro ⟨z, ⟨v, r, outv, out₂, hrunv, htr, rfl⟩, rfl⟩
      refine ⟨v, T.compute_eq_some_iff.mpr
        ⟨r, out ++ outv, out₂, ?_, htr, (List.append_assoc _ _ _).symm⟩⟩
      rw [T.runFrom_append, hrun, Option.bind_some]
      dsimp only
      rw [hrunv]
      rfl
  have hne : (stateSuffixOutSet T q).Nonempty := by
    obtain ⟨y, hy⟩ := outSet_nonempty_iff.mpr hu
    rw [hout_eq] at hy
    obtain ⟨z, hz, _⟩ := hy
    exact ⟨z, hz⟩
  rw [fHat, stateLcp, hout_eq, lcpSet_append_left out hne]

/-- Refinement `~_T ≤ ~_{||T||}` (`main.tex:243-247`): words in `Pref(dom(||T||))` reaching the
same state of `T` are syntactically equivalent modulo `~_{||T||}`. -/
theorem stateEquiv_le_syntacticCongr {Q : Type w} (T : SubsequentialTransducer α β Q)
    {u v : List α} (hu : u ∈ prefSet (partDom T.compute)) (hv : v ∈ prefSet (partDom T.compute))
    (heq : T.stateEquiv u v) :
    syntacticCongr T.compute u v := by
  have hqu : ∃ q, T.toPartialDFA.eval u = some q :=
    T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
      (by rwa [← T.partDom_compute_eq_accepts])
  obtain ⟨q, hqu⟩ := hqu
  have hqv : T.toPartialDFA.eval v = some q := (SubsequentialTransducer.stateEquiv_iff.mp heq) ▸ hqu
  rw [← T.runFrom_start_fst_eq_eval] at hqu hqv
  cases hru : T.runFrom T.start u with
  | none => simp [hru] at hqu
  | some pu =>
    rcases pu with ⟨qu, outu⟩
    simp only [hru, Option.map_some, Option.some.injEq] at hqu
    subst hqu
    cases hrv : T.runFrom T.start v with
    | none => simp [hrv] at hqv
    | some pv =>
      rcases pv with ⟨qv, outv⟩
      simp only [hrv, Option.map_some, Option.some.injEq] at hqv
      subst hqv
      have hfu : fHat T.compute u = outu ++ stateLcp T qv :=
        fHat_compute_eq_output_append T hru hu
      have hfv : fHat T.compute v = outv ++ stateLcp T qv :=
        fHat_compute_eq_output_append T hrv hv
      intro w
      have hrun_u : T.runFrom T.start (u ++ w) =
          (T.runFrom qv w).map fun (r, outw) ↦ (r, outu ++ outw) := by
        rw [T.runFrom_append, hru]; rfl
      have hrun_v : T.runFrom T.start (v ++ w) =
          (T.runFrom qv w).map fun (r, outw) ↦ (r, outv ++ outw) := by
        rw [T.runFrom_append, hrv]; rfl
      cases hrw : T.runFrom qv w with
      | none =>
        simp [SubsequentialTransducer.compute_eq_bind, hrun_u, hrun_v, hrw]
      | some pw =>
        rcases pw with ⟨r, outw⟩
        cases htr : T.term r with
        | none =>
          simp [SubsequentialTransducer.compute_eq_bind, hrun_u, hrun_v, hrw, htr]
        | some outt =>
          have hcu : T.compute (u ++ w) = some (outu ++ (outw ++ outt)) :=
            T.compute_eq_some_iff.mpr ⟨r, outu ++ outw, outt, by simp [hrun_u, hrw], htr,
              (List.append_assoc _ _ _).symm⟩
          have hcv : T.compute (v ++ w) = some (outv ++ (outw ++ outt)) :=
            T.compute_eq_some_iff.mpr ⟨r, outv ++ outw, outt, by simp [hrun_v, hrw], htr,
              (List.append_assoc _ _ _).symm⟩
          rw [hcu, hcv, hfu, hfv, Option.map_some, Option.map_some, Option.some.injEq]
          simp only [leftQuot, List.length_append, ← List.drop_drop, List.drop_left]

/-- Corollary (`main.tex:250-251`): a partial function `f : α* ⇀ β*` is subsequential if and only
if Choffrut's syntactic congruence `~_f` has finite index. -/
theorem isSubsequential_iff_finite_syntacticQuotient (f : List α → Option (List β)) :
    IsSubsequential f ↔ Finite (Quotient (syntacticCongrSetoid f)) := by
  constructor
  · intro hsub
    obtain ⟨Q, hQfin, T, rfl⟩ := isSubsequential_iff.mp hsub
    let g : Quotient (syntacticCongrSetoid T.compute) → Q :=
      fun c ↦
        let u := (Quotient.exists_rep c).choose
        (T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact u.2)).choose
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ hgc
      let u₁ := (Quotient.exists_rep c₁).choose
      let u₂ := (Quotient.exists_rep c₂).choose
      have hc₁ : Quotient.mk (syntacticCongrSetoid T.compute) u₁ = c₁ :=
        (Quotient.exists_rep c₁).choose_spec
      have hc₂ : Quotient.mk (syntacticCongrSetoid T.compute) u₂ = c₂ :=
        (Quotient.exists_rep c₂).choose_spec
      have hev₁ : T.toPartialDFA.eval u₁.1 = some (g c₁) :=
        (T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact u₁.2)).choose_spec
      have hev₂ : T.toPartialDFA.eval u₂.1 = some (g c₂) :=
        (T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact u₂.2)).choose_spec
      have hse : T.stateEquiv u₁.1 u₂.1 := by
        rw [SubsequentialTransducer.stateEquiv_iff, hev₁, hev₂, hgc]
      rw [← hc₁, ← hc₂]
      exact Quotient.sound (stateEquiv_le_syntacticCongr T u₁.2 u₂.2 hse)
    exact Finite.of_injective g hg_inj
  · intro hfin
    have : Finite (Quotient (syntacticCongrSetoid f)) := hfin
    have : Finite (Option (Quotient (syntacticCongrSetoid f))) := inferInstance
    rw [← choffrutTransducer_compute f]
    exact isSubsequential_of_transducer

/-! ### Quotient Transducer `T_~` and Lemma `lem:sim_quotient` (`main.tex:255-291`) -/

/-- Definition (`main.tex:255-265`): quotient transducer `T_~` induced by a right-invariant
equivalence `S` on `Pref(dom(||T||))` refining `~_T` (for nonempty domain `dom(||T||)`). -/
noncomputable def quotientTransducer {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1) :
    SubsequentialTransducer α β (Quotient S) where
  start := Quotient.mk S ⟨[], nil_mem_prefSet_iff.mpr hne⟩
  trans c a := by
    classical
    exact Quotient.liftOn c
      (fun u ↦
        if h : u.1 ++ [a] ∈ prefSet (partDom T.compute) then
          (T.toPartialDFA.eval u.1).bind fun q ↦
            (T.outFrom q [a]).map fun out ↦ (Quotient.mk S ⟨u.1 ++ [a], h⟩, out)
        else none)
      (fun u v huv ↦ by
        have hse : T.stateEquiv u.1 v.1 := hRef u v huv
        have hsyn : syntacticCongr T.compute u.1 v.1 :=
          stateEquiv_le_syntacticCongr T u.2 v.2 hse
        have hiff : u.1 ++ [a] ∈ prefSet (partDom T.compute) ↔
            v.1 ++ [a] ∈ prefSet (partDom T.compute) :=
          syntacticCongr_mem_prefSet_iff hsyn [a]
        by_cases hu : u.1 ++ [a] ∈ prefSet (partDom T.compute)
        · have hv : v.1 ++ [a] ∈ prefSet (partDom T.compute) := hiff.mp hu
          simp only [hu, hv, ↓reduceDIte]
          rw [SubsequentialTransducer.stateEquiv_iff.mp hse]
          cases h1 : T.toPartialDFA.eval v.1 with
          | none => simp
          | some q =>
            simp only [Option.bind_some]
            cases h2 : T.outFrom q [a] with
            | none => simp
            | some out =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
              exact Quotient.sound (s := S) (hRI u v a hu hv huv)
        · have hv : v.1 ++ [a] ∉ prefSet (partDom T.compute) := fun h ↦ hu (hiff.mpr h)
          simp only [hu, hv, ↓reduceDIte])
  term c :=
    Quotient.liftOn c
      (fun u ↦ (T.toPartialDFA.eval u.1).bind T.term)
      (fun u v huv ↦ by
        rw [SubsequentialTransducer.stateEquiv_iff.mp (hRef u v huv)])

/-- Single-step helper for `quotientTransducer`. -/
private theorem quotientTransducer_trans_mk {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    (u : prefSet (partDom T.compute)) (a : α) :
    (quotientTransducer T hne S hRI hRef).trans (Quotient.mk S u) a = by
      classical
      exact if h : u.1 ++ [a] ∈ prefSet (partDom T.compute) then
        (T.toPartialDFA.eval u.1).bind fun q ↦
          (T.outFrom q [a]).map fun out ↦ (Quotient.mk S ⟨u.1 ++ [a], h⟩, out)
      else none := rfl

/-- Lemma `lem:sim_quotient` (`main.tex:267-291`, run formula): for all `u, v` with
`u ++ v ∈ Pref(dom(||T||))` and `δ(s, u) = q`, running `T_~` from `[u]_~` on `v` reaches
`[u ++ v]_~` and emits `ω(q, v)`. -/
theorem quotientTransducer_runFrom {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    (u : prefSet (partDom T.compute)) (v : List α)
    (huv : u.1 ++ v ∈ prefSet (partDom T.compute))
    {q : Q} (hq : T.toPartialDFA.eval u.1 = some q) :
    (quotientTransducer T hne S hRI hRef).runFrom (Quotient.mk S u) v =
      (T.outFrom q v).map fun out ↦ (Quotient.mk S ⟨u.1 ++ v, huv⟩, out) := by
  classical
  induction v generalizing u q with
  | nil =>
    simp only [SubsequentialTransducer.runFrom_nil, SubsequentialTransducer.outFrom_nil,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    exact Subtype.ext (List.append_nil u.1).symm
  | cons a v ih =>
    have hua : u.1 ++ [a] ∈ prefSet (partDom T.compute) :=
      prefSet_prefix_closed (v := v) (by simpa [List.append_assoc] using huv)
    obtain ⟨q', hq'⟩ := T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
      (by rwa [← T.partDom_compute_eq_accepts])
    have hstep : T.toPartialDFA.step q a = some q' := by
      rw [PartialDFA.eval_append_singleton, hq, Option.bind_some] at hq'
      exact hq'
    have htrans_some : ∃ out₁, T.trans q a = some (q', out₁) := by
      rw [T.toPartialDFA_step] at hstep
      cases ht : T.trans q a with
      | none => simp [ht] at hstep
      | some p =>
        rcases p with ⟨q₁, out₁⟩
        simp only [ht, Option.map_some, Option.some.injEq] at hstep
        subst hstep
        exact ⟨out₁, rfl⟩
    obtain ⟨out₁, hout₁⟩ := htrans_some
    have houta : T.outFrom q [a] = some out₁ := by
      rw [T.outFrom_singleton, hout₁]
      rfl
    rw [SubsequentialTransducer.runFrom_cons, quotientTransducer_trans_mk]
    simp only [hua, ↓reduceDIte, hq, Option.bind_some, houta, Option.map_some]
    have huv' : (u.1 ++ [a]) ++ v ∈ prefSet (partDom T.compute) := by
      simpa [List.append_assoc] using huv
    rw [ih ⟨u.1 ++ [a], hua⟩ huv' hq']
    have hout_cons : T.outFrom q (a :: v) = (T.outFrom q' v).map (out₁ ++ ·) := by
      rw [T.outFrom_eq_map_snd, SubsequentialTransducer.runFrom_cons, hout₁, Option.bind_some]
      cases hrv : T.runFrom q' v <;> simp [T.outFrom_eq_map_snd, hrv]
    rw [hout_cons]
    cases T.outFrom q' v with
    | none => simp
    | some out₂ =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      congr 1
      exact Subtype.ext (by simp [List.append_assoc])

/-- Lemma `lem:sim_quotient` (`main.tex:269`): `ω_~([α]_~, β) = ω(δ(s, α), β)` whenever
`αβ ∈ Pref(dom(||T||))`. -/
theorem quotientTransducer_outFrom {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    (u : prefSet (partDom T.compute)) (v : List α)
    (huv : u.1 ++ v ∈ prefSet (partDom T.compute))
    {q : Q} (hq : T.toPartialDFA.eval u.1 = some q) :
    (quotientTransducer T hne S hRI hRef).outFrom (Quotient.mk S u) v = T.outFrom q v := by
  rw [SubsequentialTransducer.outFrom_eq_map_snd]
  rw [quotientTransducer_runFrom T hne S hRI hRef u v huv hq]
  cases T.outFrom q v <;> rfl

/-- Exact evaluation of the underlying DFA of `T_~` on any input word `w`. -/
theorem quotientTransducer_eval {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    (w : List α) :
    (quotientTransducer T hne S hRI hRef).toPartialDFA.eval w = by
      classical
      exact if h : w ∈ prefSet (partDom T.compute) then
        some (Quotient.mk S ⟨w, h⟩)
      else none := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : ([] : List α) ∈ prefSet (partDom T.compute) := nil_mem_prefSet_iff.mpr hne
    rw [PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start]
    simp [quotientTransducer, h0]
  | append_singleton w a ih =>
    rw [PartialDFA.eval_append_singleton, ih]
    by_cases hw : w ∈ prefSet (partDom T.compute)
    · simp only [hw, ↓reduceDIte, Option.bind_some]
      rw [SubsequentialTransducer.toPartialDFA_step, quotientTransducer_trans_mk]
      by_cases hwa : w ++ [a] ∈ prefSet (partDom T.compute)
      · simp only [hwa, ↓reduceDIte]
        obtain ⟨q, hq⟩ := T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact hw)
        obtain ⟨q', hq'⟩ := T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact hwa)
        rw [PartialDFA.eval_append_singleton, hq, Option.bind_some, T.toPartialDFA_step] at hq'
        cases ht : T.trans q a with
        | none => simp [ht] at hq'
        | some p =>
          rcases p with ⟨q₁, out₁⟩
          have hout : T.outFrom q [a] = some out₁ := by
            rw [T.outFrom_singleton, ht]; rfl
          simp [hq, hout]
      · simp [hwa]
    · have hwa : w ++ [a] ∉ prefSet (partDom T.compute) := fun h ↦ hw (prefSet_prefix_closed h)
      simp [hw, hwa]

/-- Output of `T_~` agrees with `T` on all words in `Pref(dom(||T||))`. -/
theorem quotientTransducer_output {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1)
    {w : List α} (hw : w ∈ prefSet (partDom T.compute)) :
    (quotientTransducer T hne S hRI hRef).output w = T.output w := by
  rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.output_eq_outFrom]
  have hnil : T.toPartialDFA.eval [] = some T.start := by
    rw [PartialDFA.eval_nil, T.toPartialDFA_start]
  exact quotientTransducer_outFrom T hne S hRI hRef ⟨[], nil_mem_prefSet_iff.mpr hne⟩ w hw hnil

/-- Lemma `lem:sim_quotient` (`main.tex:271`): the quotient transducer `T_~` is equivalent
to `T`. -/
theorem quotientTransducer_compute {Q : Type w} (T : SubsequentialTransducer α β Q)
    (hne : (partDom T.compute).Nonempty)
    (S : Setoid (prefSet (partDom T.compute)))
    (hRI : ∀ (u v : prefSet (partDom T.compute)) (a : α)
      (hu : u.1 ++ [a] ∈ prefSet (partDom T.compute))
      (hv : v.1 ++ [a] ∈ prefSet (partDom T.compute)),
      S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩)
    (hRef : ∀ u v : prefSet (partDom T.compute), S.r u v → T.stateEquiv u.1 v.1) :
    (quotientTransducer T hne S hRI hRef).compute = T.compute := by
  classical
  funext w
  by_cases hw : w ∈ prefSet (partDom T.compute)
  · have hnil : T.toPartialDFA.eval [] = some T.start := by
      rw [PartialDFA.eval_nil, T.toPartialDFA_start]
    have hrun := quotientTransducer_runFrom T hne S hRI hRef
      ⟨[], nil_mem_prefSet_iff.mpr hne⟩ w hw hnil
    rw [SubsequentialTransducer.compute_eq_bind]
    change ((quotientTransducer T hne S hRI hRef).runFrom
      (Quotient.mk S ⟨[], nil_mem_prefSet_iff.mpr hne⟩) w).bind _ = T.compute w
    rw [hrun]
    cases hr : T.runFrom T.start w with
    | none =>
      have hout : T.outFrom T.start w = none := by rw [T.outFrom_eq_map_snd, hr]; rfl
      simp [SubsequentialTransducer.compute_eq_bind, hr, hout]
    | some p =>
      rcases p with ⟨q, out₁⟩
      have hout : T.outFrom T.start w = some out₁ := by rw [T.outFrom_eq_map_snd, hr]; rfl
      have hev : T.toPartialDFA.eval w = some q := by
        rw [PartialDFA.eval_eq_evalFrom, T.toPartialDFA_start]
        exact (T.runFrom_eq_some_iff.mp hr).1
      rw [hout]
      simp only [Option.map_some, Option.bind_some]
      change ((T.toPartialDFA.eval ([] ++ w)).bind T.term).map (out₁ ++ ·) = T.compute w
      rw [List.nil_append, hev, Option.bind_some]
      simp [SubsequentialTransducer.compute_eq_bind, hr]
  · have hev : (quotientTransducer T hne S hRI hRef).toPartialDFA.eval w = none := by
      rw [quotientTransducer_eval]
      simp [hw]
    have hrun_none : (quotientTransducer T hne S hRI hRef).runFrom
        (quotientTransducer T hne S hRI hRef).start w = none := by
      rw [← (quotientTransducer T hne S hRI hRef).runFrom_start_fst_eq_eval] at hev
      cases h : (quotientTransducer T hne S hRI hRef).runFrom
          (quotientTransducer T hne S hRI hRef).start w with
      | none => rfl
      | some p => simp [h] at hev
    have hTnone : T.compute w = none := by
      cases h : T.compute w with
      | none => rfl
      | some y => exact (hw (subset_prefSet (mem_partDom.mpr ⟨y, h⟩))).elim
    rw [SubsequentialTransducer.compute_eq_bind, hrun_none, Option.bind_none, hTnone]

end SyntacticCongruence

end Papers.arxiv_2606_29405
