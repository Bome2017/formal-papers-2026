module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carfagna, Giovanni Manzini,
   "Solving Square-Submatrix Equation Systems", arXiv:2608.13408,
   https://arxiv.org/abs/2608.13408. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2608_13408.Defs
public import Papers.arxiv_2608_13408.SpecialDigits
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Splitting Operations: Lemma 8 (`SpecialSplit`) and Lemma 9 (`SimpleSplit`)

Formalizes the two 2D square-splitting subroutines of
*Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408`) uniformly across all four
corner types `t ∈ {0, 1, 2, 3}` using `TypedEquation.subSquare` and `Cslib.Algorithms.Lean.TimeM`:

* **Lemma 8 (`lemma:specialsplit`, `main.tex:572-618`)**: `specialSplitM k E` splits any list of
  `k`-special equations `E` in `≤ 4 (k + 1) |E|` elementary steps into `(E₁, E₂)` such that:
  1. `E₁` is `(k + 1)`-short and `k`-special;
  2. `E₂` is `(k + 1)`-special;
  3. `E₁ ∪ E₂ ≡ E`;
  4. `|E₁| ≤ |E|`, `|E₂| ≤ 3 |E|`, so `|E₁| + |E₂| ≤ 4 |E|`.
* **Lemma 9 (`lemma:simplesplit`, `main.tex:640-687`)**: `simpleSplitM k E` splits any list of
  `k`-special and `(k + 1)`-short equations `E` in `≤ 1153 * max k 1 * |E|` elementary steps
  (hence `O(k |E|)` for `k > 0`, and `O(|E|)` at `k = 0`) into an equivalent `k`-special and
  `k`-short system `F'` of size `≤ 1089 |E|`.

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset Cslib.Algorithms.Lean

/-! ## Generic Covering-to-Equivalence Bridge -/

private theorem isKSpecial_shiftBy_mul_pow {k len bound z : ℕ} {dir : Bool} {coord : ℕ}
    (hb : InBounds1D dir coord len bound) (hz : z * 16 ^ k < len) (hsp : IsKSpecial k coord) :
    IsKSpecial k (shiftBy dir coord (z * 16 ^ k)) := by
  cases dir with
  | false =>
    rw [shiftBy_false]
    exact isKSpecial_add_mul_pow.mpr hsp
  | true =>
    rw [shiftBy_true]
    have hle := hb.len_sub_one_le rfl
    exact (isKSpecial_sub_mul_pow (by omega)).mpr hsp

private theorem typedEquation_corner_ge {m n : ℕ} (e : TypedEquation m n) :
    (cornerRowBottom e.corner = true → e.len - 1 ≤ e.r₁) ∧
    (cornerRowBottom e.corner = true → e.len - 1 ≤ e.r₂) ∧
    (cornerColRight e.corner = true → e.len - 1 ≤ e.c₁) ∧
    (cornerColRight e.corner = true → e.len - 1 ≤ e.c₂) :=
  ⟨e.r₁_bound.len_sub_one_le, e.r₂_bound.len_sub_one_le,
    e.c₁_bound.len_sub_one_le, e.c₂_bound.len_sub_one_le⟩

private theorem typedEquiv_of_cover_single {m n : ℕ} {e : TypedEquation m n}
    {L : List (TypedEquation m n)}
    (hsound : ∀ f ∈ L, ∀ p q, f.toEquation.Pairs p q → e.toEquation.Pairs p q)
    (hcov : ∀ (u v : ℕ) (hu : u < e.len) (hv : v < e.len),
      ∃ f ∈ L, f.toEquation.Pairs (e.cell₁ u v hu hv) (e.cell₂ u v hu hv)) :
    TypedEquiv L.toFinset {e} := by
  rw [typedEquiv_iff, equiv_iff]
  intro p q
  constructor
  · refine posGraph_reachable_of_forall_pairs fun eq heq x y hxy => ?_
    rcases mem_image.mp heq with ⟨f, hf, rfl⟩
    have hfL : f ∈ L := List.mem_toFinset.mp hf
    by_cases hxy_eq : x = y
    · rw [hxy_eq]
    · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr
        ⟨hxy_eq, e.toEquation, mem_image_of_mem _ (mem_singleton_self e), hsound f hfL x y hxy⟩)
  · refine posGraph_reachable_of_forall_pairs fun eq heq x y hxy => ?_
    rcases mem_image.mp heq with ⟨e', he', rfl⟩
    rw [mem_singleton.mp he'] at hxy
    rw [TypedEquation.toEquation_pairs_iff] at hxy
    rcases hxy with ⟨u, v, hu, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨f, hfL, hfp⟩ := hcov u v hu hv
      by_cases hxy_eq : e.cell₁ u v hu hv = e.cell₂ u v hu hv
      · rw [hxy_eq]
      · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr
          ⟨hxy_eq, f.toEquation, mem_image_of_mem _ (List.mem_toFinset.mpr hfL), hfp⟩)
    · obtain ⟨f, hfL, hfp⟩ := hcov u v hu hv
      by_cases hxy_eq : e.cell₂ u v hu hv = e.cell₁ u v hu hv
      · rw [hxy_eq]
      · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr
          ⟨hxy_eq, f.toEquation, mem_image_of_mem _ (List.mem_toFinset.mpr hfL), hfp.symm⟩)

private theorem typedEquiv_flatMap {m n : ℕ} {E : List (TypedEquation m n)}
    {f : TypedEquation m n → List (TypedEquation m n)}
    (hf : ∀ e ∈ E, TypedEquiv (f e).toFinset {e}) :
    TypedEquiv (E.flatMap f).toFinset E.toFinset := by
  induction E with
  | nil => simp only [List.flatMap_nil]; exact TypedEquiv.refl _
  | cons e es ih =>
    simp only [List.flatMap_cons, List.toFinset_append, List.toFinset_cons]
    have h1 := hf e (List.mem_cons_self)
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem e hx))
    have hcons : insert e es.toFinset = {e} ∪ es.toFinset := by ext x; simp
    rw [hcons]
    exact h1.union h2

/-! ## Lemma 8 (`lemma:specialsplit`, `main.tex:572-618`): `SpecialSplit` -/

/-- Single-equation step of `SpecialSplit(E, k)` (`main.tex:579-618`), returning
`(E₁_piece, E₂_piece)` in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def specialSplitEqM {m n : ℕ} (k : ℕ) (e : TypedEquation m n) :
    TimeM ℕ (List (TypedEquation m n) × List (TypedEquation m n)) :=
  if hshort : e.len ≤ 2 * 16 ^ (k + 1) then
    ⟨([e], []), 1⟩
  else
    let sr := cornerRowBottom e.corner
    let sc := cornerColRight e.corner
    let c0 := e.withCorner 0
    let c1 := e.withCorner 1
    let c2 := e.withCorner 2
    let c3 := e.withCorner 3
    if IsKSpecialEq (k + 1) c0 then
      ⟨([], [c0]), k + 1⟩
    else if IsKSpecialEq (k + 1) c1 then
      ⟨([], [c1]), k + 1⟩
    else if IsKSpecialEq (k + 1) c2 then
      ⟨([], [c2]), k + 1⟩
    else if IsKSpecialEq (k + 1) c3 then
      ⟨([], [c3]), k + 1⟩
    else do
      let d ← findSpecialShiftM 5 sr sc sr sc e.r₁ e.c₁ e.r₂ e.c₂ (k + 1)
      let α ← findSpecialShiftM 0 sr (!sc) sr (!sc)
        e.r₁ (shiftBy sc e.c₁ (e.len - 1)) e.r₂ (shiftBy sc e.c₂ (e.len - 1)) (k + 1)
      let β ← findSpecialShiftM 0 (!sr) sc (!sr) sc
        (shiftBy sr e.r₁ (e.len - 1)) e.c₁ (shiftBy sr e.r₂ (e.len - 1)) e.c₂ (k + 1)
      let _ ← TimeM.tick 1
      if hok : 0 < d ∧ d < e.len ∧ α < e.len ∧ β < e.len then
        let e₁ := e.subSquare 0 0 d false false hok.1 (by omega) (by omega)
        let e₂ := e.subSquare d d (e.len - d) false false (by omega) (by omega) (by omega)
        let e₃ := e.subSquare α 0 (e.len - α) false true (by omega) (by omega) (by omega)
        let e₄ := e.subSquare 0 β (e.len - β) true false (by omega) (by omega) (by omega)
        pure ([e₁], [e₂, e₃, e₄])
      else
        pure ([e], [])

/-- Full `SpecialSplit(E, k)` over a list of `k`-special equations (`main.tex:572-574`). -/
def specialSplitM {m n : ℕ} (k : ℕ) :
    List (TypedEquation m n) → TimeM ℕ (List (TypedEquation m n) × List (TypedEquation m n))
  | [] => pure ([], [])
  | e :: es => do
    let p₁ ← specialSplitEqM k e
    let p₂ ← specialSplitM k es
    pure (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2)

private theorem specialSplitEqM_spec {m n : ℕ} {k : ℕ} {e : TypedEquation m n}
    (hspec : IsKSpecialEq k e) :
    let res := specialSplitEqM k e
    res.time ≤ 4 * (k + 1) ∧
    res.ret.1.length ≤ 1 ∧ res.ret.2.length ≤ 3 ∧
    (∀ f ∈ res.ret.1, IsKShort (k + 1) f ∧ IsKSpecialEq k f) ∧
    (∀ f ∈ res.ret.2, IsKSpecialEq (k + 1) f) ∧
    TypedEquiv (res.ret.1 ++ res.ret.2).toFinset {e} := by
  unfold specialSplitEqM
  dsimp only
  split_ifs with hshort hc0 hc1 hc2 hc3
  · refine ⟨by dsimp; omega, by simp, by simp, ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact ⟨isKShort_iff.mpr hshort, hspec⟩
    · intro f hf; simp at hf
    · simp only [List.append_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact TypedEquiv.refl _
  · refine ⟨by dsimp; omega, by simp, by simp, by intro f hf; simp at hf, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact hc0
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        typedEquiv_iff, image_singleton, TypedEquation.withCorner_toEquation]
      exact Equiv.refl _
  · refine ⟨by dsimp; omega, by simp, by simp, by intro f hf; simp at hf, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact hc1
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        typedEquiv_iff, image_singleton, TypedEquation.withCorner_toEquation]
      exact Equiv.refl _
  · refine ⟨by dsimp; omega, by simp, by simp, by intro f hf; simp at hf, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact hc2
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        typedEquiv_iff, image_singleton, TypedEquation.withCorner_toEquation]
      exact Equiv.refl _
  · refine ⟨by dsimp; omega, by simp, by simp, by intro f hf; simp at hf, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact hc3
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        typedEquiv_iff, image_singleton, TypedEquation.withCorner_toEquation]
      exact Equiv.refl _
  · have hlong : 2 * 16 ^ (k + 1) < e.len := Nat.lt_of_not_ge hshort
    have hpow : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by omega)
    have h16 : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ']
    have h9 : repDigit (5 + 4) (k + 1) < 10 * 16 ^ k := repDigit_nine_lt k
    have h45 : repDigit (0 + 4) (k + 1) < repDigit 5 (k + 1) := repDigit_four_lt_five (by omega)
    have h5pos : 5 ≤ repDigit 5 (k + 1) := by
      have := repDigit_mono_len 5 (Nat.succ_le_succ (Nat.zero_le k))
      simpa using this
    set sr := cornerRowBottom e.corner
    set sc := cornerColRight e.corner
    obtain ⟨hr1_ge, hr2_ge, hc1_ge, hc2_ge⟩ := typedEquation_corner_ge e
    have hd_spec := findSpecialShiftDir_spec (y := 5) (k := k + 1) (by omega) sr sc
      (r₁ := e.r₁) (c₁ := e.c₁) (r₂ := e.r₂) (c₂ := e.c₂)
      (fun h => by have := hr1_ge h; omega) (fun h => by have := hc1_ge h; omega)
      (fun h => by have := hr2_ge h; omega) (fun h => by have := hc2_ge h; omega)
    set d := (findSpecialShiftM 5 sr sc sr sc e.r₁ e.c₁ e.r₂ e.c₂ (k + 1)).ret
    have hα_spec := findSpecialShiftDir_spec (y := 0) (k := k + 1) (by omega) sr (!sc)
      (r₁ := e.r₁) (c₁ := shiftBy sc e.c₁ (e.len - 1))
      (r₂ := e.r₂) (c₂ := shiftBy sc e.c₂ (e.len - 1))
      (fun h => by have := hr1_ge h; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
      (fun h => by have := hr2_ge h; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
    set α := (findSpecialShiftM 0 sr (!sc) sr (!sc)
      e.r₁ (shiftBy sc e.c₁ (e.len - 1)) e.r₂ (shiftBy sc e.c₂ (e.len - 1)) (k + 1)).ret
    have hβ_spec := findSpecialShiftDir_spec (y := 0) (k := k + 1) (by omega) (!sr) sc
      (r₁ := shiftBy sr e.r₁ (e.len - 1)) (c₁ := e.c₁)
      (r₂ := shiftBy sr e.r₂ (e.len - 1)) (c₂ := e.c₂)
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by have := hc1_ge h; omega)
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by have := hc2_ge h; omega)
    set β := (findSpecialShiftM 0 (!sr) sc (!sr) sc
      (shiftBy sr e.r₁ (e.len - 1)) e.c₁ (shiftBy sr e.r₂ (e.len - 1)) e.c₂ (k + 1)).ret
    have hd_lo : repDigit 5 (k + 1) ≤ d := hd_spec.2.1
    have hd_hi : d ≤ repDigit 9 (k + 1) := hd_spec.2.2.1
    have hα_hi : α ≤ repDigit 4 (k + 1) := hα_spec.2.2.1
    have hβ_hi : β ≤ repDigit 4 (k + 1) := hβ_spec.2.2.1
    have h2d : 2 * d < e.len := by omega
    have hαd : α < d := by omega
    have hβd : β < d := by omega
    have hok : 0 < d ∧ d < e.len ∧ α < e.len ∧ β < e.len := by omega
    have htime : (do
        let d' ← findSpecialShiftM 5 sr sc sr sc e.r₁ e.c₁ e.r₂ e.c₂ (k + 1)
        let α' ← findSpecialShiftM 0 sr (!sc) sr (!sc)
          e.r₁ (shiftBy sc e.c₁ (e.len - 1)) e.r₂ (shiftBy sc e.c₂ (e.len - 1)) (k + 1)
        let β' ← findSpecialShiftM 0 (!sr) sc (!sr) sc
          (shiftBy sr e.r₁ (e.len - 1)) e.c₁ (shiftBy sr e.r₂ (e.len - 1)) e.c₂ (k + 1)
        let _ ← TimeM.tick 1
        if hok' : 0 < d' ∧ d' < e.len ∧ α' < e.len ∧ β' < e.len then
          let e₁ := e.subSquare 0 0 d' false false hok'.1 (by omega) (by omega)
          let e₂ := e.subSquare d' d' (e.len - d') false false (by omega) (by omega) (by omega)
          let e₃ := e.subSquare α' 0 (e.len - α') false true (by omega) (by omega) (by omega)
          let e₄ := e.subSquare 0 β' (e.len - β') true false (by omega) (by omega) (by omega)
          pure ([e₁], [e₂, e₃, e₄])
        else pure ([e], [])).time ≤ 4 * (k + 1) := by
      simp only [TimeM.time_bind, TimeM.time_tick, findSpecialShiftM_time]
      split_ifs <;> simp [TimeM.time_pure] <;> omega
    refine ⟨htime, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hok]
      simp only [TimeM.ret_pure, List.length_cons, List.length_nil]
      omega
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hok]
      simp only [TimeM.ret_pure, List.length_cons, List.length_nil]
      omega
    · intro f hf
      simp only [TimeM.ret_bind] at hf
      rw [dite_eq_left hok] at hf
      simp only [TimeM.ret_pure, List.mem_singleton] at hf
      subst hf
      refine ⟨isKShort_iff.mpr (by simp; omega), isKSpecialEq_iff.mpr ?_⟩
      rcases isKSpecialEq_iff.mp hspec with ⟨hr1, hc1, hr2, hc2⟩
      simp [shiftBy_zero, hr1, hc1, hr2, hc2]
    · intro f hf
      simp only [TimeM.ret_bind] at hf
      rw [dite_eq_left hok] at hf
      simp only [TimeM.ret_pure, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [isKSpecialEq_iff]
        simpa [sr, sc] using hd_spec.2.2.2
      · rw [isKSpecialEq_iff]
        simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
          TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        have heq1 : shiftBy sc e.c₁ (e.len - α - 1) =
            shiftBy (!sc) (shiftBy sc e.c₁ (e.len - 1)) α := by
          rw [show e.len - α - 1 = (e.len - 1) - α by omega]
          exact shiftBy_sub_eq_shiftBy_not (by omega) hc1_ge
        have heq2 : shiftBy sc e.c₂ (e.len - α - 1) =
            shiftBy (!sc) (shiftBy sc e.c₂ (e.len - 1)) α := by
          rw [show e.len - α - 1 = (e.len - 1) - α by omega]
          exact shiftBy_sub_eq_shiftBy_not (by omega) hc2_ge
        exact ⟨hα_spec.2.2.2.1, heq1.symm ▸ hα_spec.2.2.2.2.1,
          hα_spec.2.2.2.2.2.1, heq2.symm ▸ hα_spec.2.2.2.2.2.2⟩
      · rw [isKSpecialEq_iff]
        simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
          TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        have heq1 : shiftBy sr e.r₁ (e.len - β - 1) =
            shiftBy (!sr) (shiftBy sr e.r₁ (e.len - 1)) β := by
          rw [show e.len - β - 1 = (e.len - 1) - β by omega]
          exact shiftBy_sub_eq_shiftBy_not (by omega) hr1_ge
        have heq2 : shiftBy sr e.r₂ (e.len - β - 1) =
            shiftBy (!sr) (shiftBy sr e.r₂ (e.len - 1)) β := by
          rw [show e.len - β - 1 = (e.len - 1) - β by omega]
          exact shiftBy_sub_eq_shiftBy_not (by omega) hr2_ge
        exact ⟨heq1.symm ▸ hβ_spec.2.2.2.1, hβ_spec.2.2.2.2.1,
          heq2.symm ▸ hβ_spec.2.2.2.2.2.1, hβ_spec.2.2.2.2.2.2⟩
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hok]
      simp only [TimeM.ret_pure, List.cons_append, List.nil_append]
      refine typedEquiv_of_cover_single ?_ ?_
      · intro f hf p q hpq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
      · intro u v hu hv
        by_cases hud : u < d
        · by_cases hvd : v < d
          · refine ⟨_, List.mem_cons_self, e.subSquare_covers 0 0 d false false hok.1
              (by omega) (by omega) (Nat.zero_le u) (by omega) (Nat.zero_le v) (by omega)⟩
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)),
              e.subSquare_covers 0 β (e.len - β) true false (by omega) (by omega) (by omega)
                (Nat.zero_le u) (by omega) (by omega) (by omega)⟩
        · by_cases hvd : v < d
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              e.subSquare_covers α 0 (e.len - α) false true (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le v) (by omega)⟩
          · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              e.subSquare_covers d d (e.len - d) false false (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)⟩

/-- **Lemma 8 (`lemma:specialsplit`, `main.tex:572-574`)**: given any list `E` of `k`-special
equations, `specialSplitM k E` computes `(E₁, E₂)` in at most `4 (k + 1) |E|` steps such that:
1. `E₁` is `(k + 1)`-short and `k`-special;
2. `E₂` is `(k + 1)`-special;
3. `E₁ ∪ E₂ ≡ E`;
4. `|E₁| ≤ |E|` and `|E₂| ≤ 3 |E|` (hence `|E₁| + |E₂| ≤ 4 |E|`). -/
theorem lemma_specialsplit {m n : ℕ} (k : ℕ) (E : List (TypedEquation m n))
    (hspec : ∀ e ∈ E, IsKSpecialEq k e) :
    let res := specialSplitM k E
    res.time ≤ 4 * (k + 1) * E.length ∧
    res.ret.1.length ≤ E.length ∧
    res.ret.2.length ≤ 3 * E.length ∧
    SysIsKShort (k + 1) res.ret.1.toFinset ∧
    SysIsKSpecial k res.ret.1.toFinset ∧
    SysIsKSpecial (k + 1) res.ret.2.toFinset ∧
    TypedEquiv (res.ret.1.toFinset ∪ res.ret.2.toFinset) E.toFinset := by
  induction E with
  | nil =>
    refine ⟨by simp [specialSplitM, TimeM.time_pure], by simp [specialSplitM, TimeM.ret_pure],
      by simp [specialSplitM, TimeM.ret_pure],
      sysIsKShort_iff.mpr (by simp [specialSplitM, TimeM.ret_pure]),
      sysIsKSpecial_iff.mpr (by simp [specialSplitM, TimeM.ret_pure]),
      sysIsKSpecial_iff.mpr (by simp [specialSplitM, TimeM.ret_pure]), ?_⟩
    simp only [specialSplitM, TimeM.ret_pure, List.toFinset_nil, union_empty]
    exact TypedEquiv.refl _
  | cons e es ih =>
    have he := specialSplitEqM_spec (k := k) (hspec e List.mem_cons_self)
    have hes := ih (fun x hx => hspec x (List.mem_cons_of_mem e hx))
    rcases he with ⟨ht1, hl11, hl12, h1short, h2spec, heq1⟩
    rcases hes with ⟨ht2, hl21, hl22, h2short, h2spec1, h2spec2, heq2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [specialSplitM, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
      have hmul : 4 * (k + 1) * (es.length + 1) = 4 * (k + 1) + 4 * (k + 1) * es.length := by
        ring
      omega
    · simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.length_append,
        List.length_cons]
      omega
    · simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.length_append,
        List.length_cons]
      omega
    · rw [sysIsKShort_iff]
      intro f hf
      simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.mem_toFinset,
        List.mem_append] at hf
      rcases hf with hf1 | hf2
      · exact (h1short f hf1).1
      · exact (sysIsKShort_iff.mp h2short) f (List.mem_toFinset.mpr hf2)
    · rw [sysIsKSpecial_iff]
      intro f hf
      simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.mem_toFinset,
        List.mem_append] at hf
      rcases hf with hf1 | hf2
      · exact (h1short f hf1).2
      · exact (sysIsKSpecial_iff.mp h2spec1) f (List.mem_toFinset.mpr hf2)
    · rw [sysIsKSpecial_iff]
      intro f hf
      simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.mem_toFinset,
        List.mem_append] at hf
      rcases hf with hf1 | hf2
      · exact h2spec f hf1
      · exact (sysIsKSpecial_iff.mp h2spec2) f (List.mem_toFinset.mpr hf2)
    · simp only [specialSplitM, TimeM.ret_bind, TimeM.ret_pure, List.toFinset_append,
        List.toFinset_cons]
      have hlhs : ((specialSplitEqM k e).ret.1.toFinset ∪ (specialSplitM k es).ret.1.toFinset) ∪
          ((specialSplitEqM k e).ret.2.toFinset ∪ (specialSplitM k es).ret.2.toFinset) =
          ((specialSplitEqM k e).ret.1 ++ (specialSplitEqM k e).ret.2).toFinset ∪
          ((specialSplitM k es).ret.1.toFinset ∪ (specialSplitM k es).ret.2.toFinset) := by
        ext x; simp only [mem_union, List.mem_toFinset, List.mem_append]; tauto
      have hrhs : insert e es.toFinset = {e} ∪ es.toFinset := by ext x; simp
      rw [hlhs, hrhs]
      exact heq1.union heq2

/-! ## Lemma 9 (`lemma:simplesplit`, `main.tex:640-687`): `SimpleSplit` -/

/-- Build the `q × q` grid of `B × B` sub-squares of `e` (where `B = 16^k`, `q = e.len / B`). -/
private def gridSquaresM {m n : ℕ} (e : TypedEquation m n) (B q : ℕ)
    (hB : 0 < B) (hq : q * B ≤ e.len) : TimeM ℕ (List (TypedEquation m n)) :=
  let rows := (List.finRange q).flatMap fun (z₁ : Fin q) =>
    (List.finRange q).map fun (z₂ : Fin q) =>
      have hu : z₁.val * B + B ≤ e.len := by
        have h1 : (z₁.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B z₁.isLt
        linarith
      have hv : z₂.val * B + B ≤ e.len := by
        have h1 : (z₂.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B z₂.isLt
        linarith
      e.subSquare (z₁.val * B) (z₂.val * B) B false false hB hu hv
  ⟨rows, q * q⟩

private theorem gridSquaresM_spec {m n k : ℕ} (e : TypedEquation m n)
    (hspec : IsKSpecialEq k e) (q : ℕ) (hq : q * 16 ^ k ≤ e.len) :
    let res := gridSquaresM e (16 ^ k) q (by positivity) hq
    res.time = q * q ∧
    res.ret.length = q * q ∧
    (∀ f ∈ res.ret, IsKShort k f ∧ IsKSpecialEq k f) ∧
    (∀ f ∈ res.ret, ∀ p q', f.toEquation.Pairs p q' → e.toEquation.Pairs p q') ∧
    (∀ (u v : ℕ) (hu : u < q * 16 ^ k) (hv : v < q * 16 ^ k),
      ∃ f ∈ res.ret, f.toEquation.Pairs
        (e.cell₁ u v (Nat.lt_of_lt_of_le hu hq) (Nat.lt_of_lt_of_le hv hq))
        (e.cell₂ u v (Nat.lt_of_lt_of_le hu hq) (Nat.lt_of_lt_of_le hv hq))) := by
  have hB : 0 < 16 ^ k := by positivity
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [gridSquaresM, List.length_flatMap]
  · intro f hf
    simp only [gridSquaresM, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hf
    rcases hf with ⟨z₁, z₂, rfl⟩
    refine ⟨isKShort_iff.mpr (by simp), isKSpecialEq_iff.mpr ?_⟩
    rcases isKSpecialEq_iff.mp hspec with ⟨hr1, hc1, hr2, hc2⟩
    have hz1 : z₁.val * 16 ^ k < e.len := by
      have h1 : (z₁.val + 1) * 16 ^ k ≤ q * 16 ^ k := Nat.mul_le_mul_right _ z₁.isLt
      linarith
    have hz2 : z₂.val * 16 ^ k < e.len := by
      have h1 : (z₂.val + 1) * 16 ^ k ≤ q * 16 ^ k := Nat.mul_le_mul_right _ z₂.isLt
      linarith
    simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
      TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
    exact ⟨isKSpecial_shiftBy_mul_pow e.r₁_bound hz1 hr1,
      isKSpecial_shiftBy_mul_pow e.c₁_bound hz2 hc1,
      isKSpecial_shiftBy_mul_pow e.r₂_bound hz1 hr2,
      isKSpecial_shiftBy_mul_pow e.c₂_bound hz2 hc2⟩
  · intro f hf p q' hpq
    simp only [gridSquaresM, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hf
    rcases hf with ⟨z₁, z₂, rfl⟩
    exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
  · intro u v hu hv
    have hz1_lt : u / 16 ^ k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hz2_lt : v / 16 ^ k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    let z₁ : Fin q := ⟨u / 16 ^ k, hz1_lt⟩
    let z₂ : Fin q := ⟨v / 16 ^ k, hz2_lt⟩
    have hu_b : z₁.val * 16 ^ k + 16 ^ k ≤ e.len := by
      have h1 : (z₁.val + 1) * 16 ^ k ≤ q * 16 ^ k := Nat.mul_le_mul_right _ z₁.isLt
      linarith
    have hv_b : z₂.val * 16 ^ k + 16 ^ k ≤ e.len := by
      have h1 : (z₂.val + 1) * 16 ^ k ≤ q * 16 ^ k := Nat.mul_le_mul_right _ z₂.isLt
      linarith
    refine ⟨e.subSquare (z₁.val * 16 ^ k) (z₂.val * 16 ^ k) (16 ^ k) false false hB hu_b hv_b,
      ?_, ?_⟩
    · simp only [gridSquaresM, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
      exact ⟨z₁, z₂, rfl⟩
    · have hu1 : z₁.val * 16 ^ k ≤ u := by
        rw [mul_comm]; exact Nat.mul_div_le u (16 ^ k)
      have hu2 : u < z₁.val * 16 ^ k + 16 ^ k := by
        have hdm := Nat.div_add_mod u (16 ^ k)
        have hml := Nat.mod_lt u hB
        rw [mul_comm] at hdm
        dsimp [z₁]; omega
      have hv1 : z₂.val * 16 ^ k ≤ v := by
        rw [mul_comm]; exact Nat.mul_div_le v (16 ^ k)
      have hv2 : v < z₂.val * 16 ^ k + 16 ^ k := by
        have hdm := Nat.div_add_mod v (16 ^ k)
        have hml := Nat.mod_lt v hB
        rw [mul_comm] at hdm
        dsimp [z₂]; omega
      exact e.subSquare_covers _ _ _ false false hB _ _ hu1 hu2 hv1 hv2

/-- One strip square covering a single `l × 16^k` bottom-edge rectangle at index `z < q`
(`main.tex:653-661`). -/
private def bottomStripEqM {m n : ℕ} (k : ℕ) (e : TypedEquation m n)
    (q z : ℕ) (_hk : 0 < k) (hlong : 2 * 16 ^ k < e.len) (hq : q = e.len / 16 ^ k)
    (hz : z < q) : TimeM ℕ (TypedEquation m n) :=
  let B := 16 ^ k
  let sr := cornerRowBottom e.corner
  let sc := cornerColRight e.corner
  let uBase := e.len - B
  if hzlast : z + 1 < q then do
    let vBase := (z + 1) * B - 1
    let α ← findSpecialShiftM 0 (!sr) sc (!sr) sc
      (shiftBy sr e.r₁ uBase) (shiftBy sc e.c₁ vBase)
      (shiftBy sr e.r₂ uBase) (shiftBy sc e.c₂ vBase) k
    let _ ← TimeM.tick 1
    if hα : α < B then
      have hu : uBase - α + (B + α) ≤ e.len := by dsimp [uBase, B]; omega
      have hv : z * B + (B + α) ≤ e.len := by
        have h1 : (z + 1) * B + B ≤ q * B := by
          have : z + 2 ≤ q := by omega
          have := Nat.mul_le_mul_right B this
          linarith
        have h2 : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
        linarith
      pure (e.subSquare (uBase - α) (z * B) (B + α) false true (by positivity) hu hv)
    else
      pure e
  else do
    let vBase := (q - 1) * B
    let α ← findSpecialShiftM 0 (!sr) (!sc) (!sr) (!sc)
      (shiftBy sr e.r₁ uBase) (shiftBy sc e.c₁ vBase)
      (shiftBy sr e.r₂ uBase) (shiftBy sc e.c₂ vBase) k
    let _ ← TimeM.tick 1
    if hα : α < B then
      have hq2 : 2 ≤ q := by
        rw [hq]; exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by omega)
      have hu : uBase - α + (B + α) ≤ e.len := by dsimp [uBase, B]; omega
      have hv : vBase - α + (B + α) ≤ e.len := by
        have h1 : B ≤ vBase := by
          have : 1 ≤ q - 1 := by omega
          simpa using Nat.mul_le_mul_right B this
        have h2 : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
        have h3 : (q - 1) * B + B = q * B := by
          have : (q - 1 + 1) * B = q * B := by rw [Nat.sub_add_cancel (by omega)]
          linarith
        omega
      pure (e.subSquare (uBase - α) (vBase - α) (B + α) false false (by positivity) hu hv)
    else
      pure e

/-- One strip square covering a single `16^k × l` right-edge rectangle at index `z < q`
(transpose of `bottomStripEqM`, `main.tex:662`). -/
private def rightStripEqM {m n : ℕ} (k : ℕ) (e : TypedEquation m n)
    (q z : ℕ) (_hk : 0 < k) (hlong : 2 * 16 ^ k < e.len) (hq : q = e.len / 16 ^ k)
    (hz : z < q) : TimeM ℕ (TypedEquation m n) :=
  let B := 16 ^ k
  let sr := cornerRowBottom e.corner
  let sc := cornerColRight e.corner
  let vBase := e.len - B
  if hzlast : z + 1 < q then do
    let uBase := (z + 1) * B - 1
    let α ← findSpecialShiftM 0 sr (!sc) sr (!sc)
      (shiftBy sr e.r₁ uBase) (shiftBy sc e.c₁ vBase)
      (shiftBy sr e.r₂ uBase) (shiftBy sc e.c₂ vBase) k
    let _ ← TimeM.tick 1
    if hα : α < B then
      have hv : vBase - α + (B + α) ≤ e.len := by dsimp [vBase, B]; omega
      have hu : z * B + (B + α) ≤ e.len := by
        have h1 : (z + 1) * B + B ≤ q * B := by
          have : z + 2 ≤ q := by omega
          have := Nat.mul_le_mul_right B this
          linarith
        have h2 : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
        linarith
      pure (e.subSquare (z * B) (vBase - α) (B + α) true false (by positivity) hu hv)
    else
      pure e
  else do
    let uBase := (q - 1) * B
    let α ← findSpecialShiftM 0 (!sr) (!sc) (!sr) (!sc)
      (shiftBy sr e.r₁ uBase) (shiftBy sc e.c₁ vBase)
      (shiftBy sr e.r₂ uBase) (shiftBy sc e.c₂ vBase) k
    let _ ← TimeM.tick 1
    if hα : α < B then
      have hq2 : 2 ≤ q := by
        rw [hq]; exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by omega)
      have hv : vBase - α + (B + α) ≤ e.len := by dsimp [vBase, B]; omega
      have hu : uBase - α + (B + α) ≤ e.len := by
        have h1 : B ≤ uBase := by
          have : 1 ≤ q - 1 := by omega
          simpa using Nat.mul_le_mul_right B this
        have h2 : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
        have h3 : (q - 1) * B + B = q * B := by
          have : (q - 1 + 1) * B = q * B := by rw [Nat.sub_add_cancel (by omega)]
          linarith
        omega
      pure (e.subSquare (uBase - α) (vBase - α) (B + α) false false (by positivity) hu hv)
    else
      pure e

private theorem repDigit_four_lt_pow {k : ℕ} (hk : 0 < k) : repDigit 4 k < 16 ^ k := by
  have h1 := repDigit_four_lt k hk
  have h16 : 16 ^ k = 16 * 16 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem bottomStripEqM_spec {m n k : ℕ} (e : TypedEquation m n)
    (q z : ℕ) (hk : 0 < k) (hlong : 2 * 16 ^ k < e.len) (hq : q = e.len / 16 ^ k)
    (hz : z < q) :
    let res := bottomStripEqM k e q z hk hlong hq hz
    res.time = k + 1 ∧
    IsKShort k res.ret ∧
    IsKSpecialEq k res.ret ∧
    (∀ p q', res.ret.toEquation.Pairs p q' → e.toEquation.Pairs p q') ∧
    (∀ (u v : ℕ), q * 16 ^ k ≤ u → ∀ (hu' : u < e.len),
      z * 16 ^ k ≤ v → ∀ (hv' : v < (z + 1) * 16 ^ k),
      res.ret.toEquation.Pairs
        (e.cell₁ u v hu' (Nat.lt_of_lt_of_le hv'
          ((Nat.mul_le_mul_right (16 ^ k) hz).trans
            (by rw [hq, mul_comm]; exact Nat.mul_div_le e.len (16 ^ k)))))
        (e.cell₂ u v hu' (Nat.lt_of_lt_of_le hv'
          ((Nat.mul_le_mul_right (16 ^ k) hz).trans
            (by rw [hq, mul_comm]; exact Nat.mul_div_le e.len (16 ^ k)))))) := by
  unfold bottomStripEqM
  dsimp only
  set B := 16 ^ k
  have hB : 0 < B := by positivity
  have h4B : repDigit (0 + 4) k < B := by simpa only [Nat.zero_add] using repDigit_four_lt_pow hk
  have hqB : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
  have hq2 : 2 ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hrem : e.len - B ≤ q * B := by
    have hdm := Nat.div_add_mod e.len B
    have hml := Nat.mod_lt e.len hB
    rw [← hq, mul_comm] at hdm
    omega
  set sr := cornerRowBottom e.corner
  set sc := cornerColRight e.corner
  obtain ⟨hr1_ge, hr2_ge, hc1_ge, hc2_ge⟩ := typedEquation_corner_ge e
  split_ifs with hzlast
  · have hv_le : (z + 1) * B + B ≤ e.len := by
      have h1 : (z + 2) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
      have h2 : (z + 2) * B = (z + 1) * B + B := by ring
      omega
    have hα_spec := findSpecialShiftDir_spec (y := 0) (k := k) (by omega) (!sr) sc
      (r₁ := shiftBy sr e.r₁ (e.len - B)) (c₁ := shiftBy sc e.c₁ ((z + 1) * B - 1))
      (r₂ := shiftBy sr e.r₂ (e.len - B)) (c₂ := shiftBy sc e.c₂ ((z + 1) * B - 1))
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have h1 := hc1_ge h
        rw [h, shiftBy_true]; omega)
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have h2 := hc2_ge h
        rw [h, shiftBy_true]; omega)
    set α := (findSpecialShiftM 0 (!sr) sc (!sr) sc
      (shiftBy sr e.r₁ (e.len - B)) (shiftBy sc e.c₁ ((z + 1) * B - 1))
      (shiftBy sr e.r₂ (e.len - B)) (shiftBy sc e.c₂ ((z + 1) * B - 1)) k).ret
    have hα : α < B := Nat.lt_of_le_of_lt hα_spec.2.2.1 h4B
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, findSpecialShiftM_time]
      rw [dite_eq_left hα]
      simp only [TimeM.time_pure, add_zero]
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKShort_iff, TypedEquation.subSquare_len]
      dsimp only [B, α] at hα ⊢; omega
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKSpecialEq_iff]
      simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
        TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
      have hr1 : shiftBy sr e.r₁ (e.len - B - α) =
          shiftBy (!sr) (shiftBy sr e.r₁ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr1_ge h; omega)
      have hr2 : shiftBy sr e.r₂ (e.len - B - α) =
          shiftBy (!sr) (shiftBy sr e.r₂ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr2_ge h; omega)
      have hc1 : shiftBy sc e.c₁ (z * B + (B + α) - 1) =
          shiftBy sc (shiftBy sc e.c₁ ((z + 1) * B - 1)) α := by
        have heq : z * B + (B + α) - 1 = ((z + 1) * B - 1) + α := by
          have : (z + 1) * B = z * B + B := by ring
          omega
        rw [heq]
        exact shiftBy_add_eq_shiftBy (fun h => by have := hc1_ge h; omega)
      have hc2 : shiftBy sc e.c₂ (z * B + (B + α) - 1) =
          shiftBy sc (shiftBy sc e.c₂ ((z + 1) * B - 1)) α := by
        have heq : z * B + (B + α) - 1 = ((z + 1) * B - 1) + α := by
          have : (z + 1) * B = z * B + B := by ring
          omega
        rw [heq]
        exact shiftBy_add_eq_shiftBy (fun h => by have := hc2_ge h; omega)
      exact ⟨hr1.symm ▸ hα_spec.2.2.2.1, hc1.symm ▸ hα_spec.2.2.2.2.1,
        hr2.symm ▸ hα_spec.2.2.2.2.2.1, hc2.symm ▸ hα_spec.2.2.2.2.2.2⟩
    · intro p q' hpq
      simp only [TimeM.ret_bind] at hpq
      rw [dite_eq_left hα] at hpq
      simp only [TimeM.ret_pure] at hpq
      exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
    · intro u v hu hu' hv hv'
      simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      have hzb : (z + 1) * B = z * B + B := by ring
      dsimp only [B, α] at hα hrem hqB hv_le hzb ⊢
      exact e.subSquare_covers _ _ _ false true _ _ _ (by omega) (by omega) hv (by omega)
  · have hq_eq : z = q - 1 := by omega
    have hqm1_ge : B ≤ (q - 1) * B := by
      simpa using Nat.mul_le_mul_right B (show 1 ≤ q - 1 by omega)
    have hqm1_add : (q - 1) * B + B = q * B := by
      have : (q - 1 + 1) * B = q * B := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    have hα_spec := findSpecialShiftDir_spec (y := 0) (k := k) (by omega) (!sr) (!sc)
      (r₁ := shiftBy sr e.r₁ (e.len - B)) (c₁ := shiftBy sc e.c₁ ((q - 1) * B))
      (r₂ := shiftBy sr e.r₂ (e.len - B)) (c₂ := shiftBy sc e.c₂ ((q - 1) * B))
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
    set α := (findSpecialShiftM 0 (!sr) (!sc) (!sr) (!sc)
      (shiftBy sr e.r₁ (e.len - B)) (shiftBy sc e.c₁ ((q - 1) * B))
      (shiftBy sr e.r₂ (e.len - B)) (shiftBy sc e.c₂ ((q - 1) * B)) k).ret
    have hα : α < B := Nat.lt_of_le_of_lt hα_spec.2.2.1 h4B
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, findSpecialShiftM_time]
      rw [dite_eq_left hα]
      simp only [TimeM.time_pure, add_zero]
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKShort_iff, TypedEquation.subSquare_len]
      dsimp only [B, α] at hα ⊢; omega
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKSpecialEq_iff]
      simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
        TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
      have hr1 : shiftBy sr e.r₁ (e.len - B - α) =
          shiftBy (!sr) (shiftBy sr e.r₁ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr1_ge h; omega)
      have hr2 : shiftBy sr e.r₂ (e.len - B - α) =
          shiftBy (!sr) (shiftBy sr e.r₂ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr2_ge h; omega)
      have hc1 : shiftBy sc e.c₁ ((q - 1) * B - α) =
          shiftBy (!sc) (shiftBy sc e.c₁ ((q - 1) * B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc1_ge h; omega)
      have hc2 : shiftBy sc e.c₂ ((q - 1) * B - α) =
          shiftBy (!sc) (shiftBy sc e.c₂ ((q - 1) * B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc2_ge h; omega)
      exact ⟨hr1.symm ▸ hα_spec.2.2.2.1, hc1.symm ▸ hα_spec.2.2.2.2.1,
        hr2.symm ▸ hα_spec.2.2.2.2.2.1, hc2.symm ▸ hα_spec.2.2.2.2.2.2⟩
    · intro p q' hpq
      simp only [TimeM.ret_bind] at hpq
      rw [dite_eq_left hα] at hpq
      simp only [TimeM.ret_pure] at hpq
      exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
    · intro u v hu hu' hv hv'
      simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      have hzb : (z + 1) * B = q * B := by rw [hq_eq, Nat.sub_add_cancel (by omega)]
      dsimp only [B, α] at hα hrem hqB hqm1_add hzb ⊢
      exact e.subSquare_covers _ _ _ false false _ _ _ (by omega) (by omega)
        (by rw [← hq_eq]; omega) (by omega)

private theorem rightStripEqM_spec {m n k : ℕ} (e : TypedEquation m n)
    (q z : ℕ) (hk : 0 < k) (hlong : 2 * 16 ^ k < e.len) (hq : q = e.len / 16 ^ k)
    (hz : z < q) :
    let res := rightStripEqM k e q z hk hlong hq hz
    res.time = k + 1 ∧
    IsKShort k res.ret ∧
    IsKSpecialEq k res.ret ∧
    (∀ p q', res.ret.toEquation.Pairs p q' → e.toEquation.Pairs p q') ∧
    (∀ (u v : ℕ), z * 16 ^ k ≤ u → ∀ (hu' : u < (z + 1) * 16 ^ k),
      q * 16 ^ k ≤ v → ∀ (hv' : v < e.len),
      res.ret.toEquation.Pairs
        (e.cell₁ u v (Nat.lt_of_lt_of_le hu'
          ((Nat.mul_le_mul_right (16 ^ k) hz).trans
            (by rw [hq, mul_comm]; exact Nat.mul_div_le e.len (16 ^ k)))) hv')
        (e.cell₂ u v (Nat.lt_of_lt_of_le hu'
          ((Nat.mul_le_mul_right (16 ^ k) hz).trans
            (by rw [hq, mul_comm]; exact Nat.mul_div_le e.len (16 ^ k)))) hv')) := by
  unfold rightStripEqM
  dsimp only
  set B := 16 ^ k
  have hB : 0 < B := by positivity
  have h4B : repDigit (0 + 4) k < B := by simpa only [Nat.zero_add] using repDigit_four_lt_pow hk
  have hqB : q * B ≤ e.len := by rw [hq, mul_comm]; exact Nat.mul_div_le e.len B
  have hq2 : 2 ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hrem : e.len - B ≤ q * B := by
    have hdm := Nat.div_add_mod e.len B
    have hml := Nat.mod_lt e.len hB
    rw [← hq, mul_comm] at hdm
    omega
  set sr := cornerRowBottom e.corner
  set sc := cornerColRight e.corner
  obtain ⟨hr1_ge, hr2_ge, hc1_ge, hc2_ge⟩ := typedEquation_corner_ge e
  split_ifs with hzlast
  · have hu_le : (z + 1) * B + B ≤ e.len := by
      have h1 : (z + 2) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
      have h2 : (z + 2) * B = (z + 1) * B + B := by ring
      omega
    have hα_spec := findSpecialShiftDir_spec (y := 0) (k := k) (by omega) sr (!sc)
      (r₁ := shiftBy sr e.r₁ ((z + 1) * B - 1)) (c₁ := shiftBy sc e.c₁ (e.len - B))
      (r₂ := shiftBy sr e.r₂ ((z + 1) * B - 1)) (c₂ := shiftBy sc e.c₂ (e.len - B))
      (fun h => by
        have h1 := hr1_ge h
        rw [h, shiftBy_true]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
      (fun h => by
        have h2 := hr2_ge h
        rw [h, shiftBy_true]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
    set α := (findSpecialShiftM 0 sr (!sc) sr (!sc)
      (shiftBy sr e.r₁ ((z + 1) * B - 1)) (shiftBy sc e.c₁ (e.len - B))
      (shiftBy sr e.r₂ ((z + 1) * B - 1)) (shiftBy sc e.c₂ (e.len - B)) k).ret
    have hα : α < B := Nat.lt_of_le_of_lt hα_spec.2.2.1 h4B
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, findSpecialShiftM_time]
      rw [dite_eq_left hα]
      simp only [TimeM.time_pure, add_zero]
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKShort_iff, TypedEquation.subSquare_len]
      dsimp only [B, α] at hα ⊢; omega
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKSpecialEq_iff]
      simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
        TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
      have hr1 : shiftBy sr e.r₁ (z * B + (B + α) - 1) =
          shiftBy sr (shiftBy sr e.r₁ ((z + 1) * B - 1)) α := by
        have heq : z * B + (B + α) - 1 = ((z + 1) * B - 1) + α := by
          have : (z + 1) * B = z * B + B := by ring
          omega
        rw [heq]
        exact shiftBy_add_eq_shiftBy (fun h => by have := hr1_ge h; omega)
      have hr2 : shiftBy sr e.r₂ (z * B + (B + α) - 1) =
          shiftBy sr (shiftBy sr e.r₂ ((z + 1) * B - 1)) α := by
        have heq : z * B + (B + α) - 1 = ((z + 1) * B - 1) + α := by
          have : (z + 1) * B = z * B + B := by ring
          omega
        rw [heq]
        exact shiftBy_add_eq_shiftBy (fun h => by have := hr2_ge h; omega)
      have hc1 : shiftBy sc e.c₁ (e.len - B - α) =
          shiftBy (!sc) (shiftBy sc e.c₁ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc1_ge h; omega)
      have hc2 : shiftBy sc e.c₂ (e.len - B - α) =
          shiftBy (!sc) (shiftBy sc e.c₂ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc2_ge h; omega)
      exact ⟨hr1.symm ▸ hα_spec.2.2.2.1, hc1.symm ▸ hα_spec.2.2.2.2.1,
        hr2.symm ▸ hα_spec.2.2.2.2.2.1, hc2.symm ▸ hα_spec.2.2.2.2.2.2⟩
    · intro p q' hpq
      simp only [TimeM.ret_bind] at hpq
      rw [dite_eq_left hα] at hpq
      simp only [TimeM.ret_pure] at hpq
      exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
    · intro u v hu hu' hv hv'
      simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      have hzb : (z + 1) * B = z * B + B := by ring
      dsimp only [B, α] at hα hrem hqB hu_le hzb ⊢
      exact e.subSquare_covers _ _ _ true false _ _ _ hu (by omega) (by omega) (by omega)
  · have hq_eq : z = q - 1 := by omega
    have hqm1_ge : B ≤ (q - 1) * B := by
      simpa using Nat.mul_le_mul_right B (show 1 ≤ q - 1 by omega)
    have hqm1_add : (q - 1) * B + B = q * B := by
      have : (q - 1 + 1) * B = q * B := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    have hα_spec := findSpecialShiftDir_spec (y := 0) (k := k) (by omega) (!sr) (!sc)
      (r₁ := shiftBy sr e.r₁ ((q - 1) * B)) (c₁ := shiftBy sc e.c₁ (e.len - B))
      (r₂ := shiftBy sr e.r₂ ((q - 1) * B)) (c₂ := shiftBy sc e.c₂ (e.len - B))
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
      (fun h => by
        have hsr : sr = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsr, shiftBy_false]; omega)
      (fun h => by
        have hsc : sc = false := Bool.eq_false_of_not_eq_true (by simpa using h)
        rw [hsc, shiftBy_false]; omega)
    set α := (findSpecialShiftM 0 (!sr) (!sc) (!sr) (!sc)
      (shiftBy sr e.r₁ ((q - 1) * B)) (shiftBy sc e.c₁ (e.len - B))
      (shiftBy sr e.r₂ ((q - 1) * B)) (shiftBy sc e.c₂ (e.len - B)) k).ret
    have hα : α < B := Nat.lt_of_le_of_lt hα_spec.2.2.1 h4B
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, findSpecialShiftM_time]
      rw [dite_eq_left hα]
      simp only [TimeM.time_pure, add_zero]
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKShort_iff, TypedEquation.subSquare_len]
      dsimp only [B, α] at hα ⊢; omega
    · simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      rw [isKSpecialEq_iff]
      simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
        TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
      have hr1 : shiftBy sr e.r₁ ((q - 1) * B - α) =
          shiftBy (!sr) (shiftBy sr e.r₁ ((q - 1) * B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr1_ge h; omega)
      have hr2 : shiftBy sr e.r₂ ((q - 1) * B - α) =
          shiftBy (!sr) (shiftBy sr e.r₂ ((q - 1) * B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hr2_ge h; omega)
      have hc1 : shiftBy sc e.c₁ (e.len - B - α) =
          shiftBy (!sc) (shiftBy sc e.c₁ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc1_ge h; omega)
      have hc2 : shiftBy sc e.c₂ (e.len - B - α) =
          shiftBy (!sc) (shiftBy sc e.c₂ (e.len - B)) α :=
        shiftBy_sub_eq_shiftBy_not (by omega) (fun h => by have := hc2_ge h; omega)
      exact ⟨hr1.symm ▸ hα_spec.2.2.2.1, hc1.symm ▸ hα_spec.2.2.2.2.1,
        hr2.symm ▸ hα_spec.2.2.2.2.2.1, hc2.symm ▸ hα_spec.2.2.2.2.2.2⟩
    · intro p q' hpq
      simp only [TimeM.ret_bind] at hpq
      rw [dite_eq_left hα] at hpq
      simp only [TimeM.ret_pure] at hpq
      exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
    · intro u v hu hu' hv hv'
      simp only [TimeM.ret_bind]
      rw [dite_eq_left hα]
      simp only [TimeM.ret_pure]
      have hzb : (z + 1) * B = q * B := by rw [hq_eq, Nat.sub_add_cancel (by omega)]
      dsimp only [B, α] at hα hrem hqB hqm1_add hzb ⊢
      exact e.subSquare_covers _ _ _ false false _ _ _
        (by rw [← hq_eq]; omega) (by omega) (by omega) (by omega)

/-- Collect a list of `TimeM ℕ α` computations sequentially, summing their times. -/
private def sequenceTimeM {α : Type*} : List (TimeM ℕ α) → TimeM ℕ (List α)
  | [] => pure []
  | m :: ms => do
    let a ← m
    let as ← sequenceTimeM ms
    pure (a :: as)

private theorem sequenceTimeM_ret {α : Type*} (ms : List (TimeM ℕ α)) :
    (sequenceTimeM ms).ret = ms.map TimeM.ret := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [sequenceTimeM, TimeM.ret_bind, ih]

private theorem sequenceTimeM_time {α : Type*} (ms : List (TimeM ℕ α)) :
    (sequenceTimeM ms).time = (ms.map TimeM.time).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [sequenceTimeM, TimeM.time_bind, ih]

/-- Single-equation step of `SimpleSplit(E, k)` (`main.tex:644-663`), returning a list of
`k`-special and `k`-short equations in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def simpleSplitEqM {m n : ℕ} (k : ℕ) (e : TypedEquation m n) :
    TimeM ℕ (List (TypedEquation m n)) :=
  if hshort : e.len ≤ 2 * 16 ^ k then
    ⟨[e], 1⟩
  else
    let B := 16 ^ k
    let q := e.len / B
    let l := e.len % B
    have hB : 0 < B := by positivity
    have hqB : q * B ≤ e.len := by rw [mul_comm]; exact Nat.mul_div_le e.len B
    if hl : l = 0 then
      gridSquaresM e B q hB hqB
    else do
      have hk : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hl0 : l = 0 := by simp [l, B, hk', Nat.mod_one]
        exact hl hl0
      have hlong : 2 * 16 ^ k < e.len := Nat.lt_of_not_ge hshort
      have hl_pos : 0 < l := Nat.pos_of_ne_zero hl
      have hqB_add : q * B + l = e.len := by rw [mul_comm]; exact Nat.div_add_mod e.len B
      let grid ← gridSquaresM e B q hB hqB
      let corner := e.subSquare (q * B) (q * B) l false false hl_pos (by omega) (by omega)
      let _ ← TimeM.tick 1
      let bot ← sequenceTimeM ((List.finRange q).map fun (z : Fin q) =>
        bottomStripEqM k e q z.val hk hlong rfl z.isLt)
      let right ← sequenceTimeM ((List.finRange q).map fun (z : Fin q) =>
        rightStripEqM k e q z.val hk hlong rfl z.isLt)
      pure (grid ++ corner :: (bot ++ right))

/-- Full `SimpleSplit(E, k)` over a list of `k`-special, `(k + 1)`-short equations
(`main.tex:640-642`). -/
def simpleSplitM {m n : ℕ} (k : ℕ) :
    List (TypedEquation m n) → TimeM ℕ (List (TypedEquation m n))
  | [] => pure []
  | e :: es => do
    let f₁ ← simpleSplitEqM k e
    let f₂ ← simpleSplitM k es
    pure (f₁ ++ f₂)

private theorem simpleSplitEqM_spec {m n k : ℕ} {e : TypedEquation m n}
    (hspec : IsKSpecialEq k e) (hshort1 : IsKShort (k + 1) e) :
    let res := simpleSplitEqM k e
    res.time ≤ 1153 * max k 1 ∧
    res.ret.length ≤ 1089 ∧
    (∀ f ∈ res.ret, IsKShort k f ∧ IsKSpecialEq k f) ∧
    TypedEquiv res.ret.toFinset {e} := by
  have hle32 : e.len ≤ 32 * 16 ^ k := by
    have h1 := isKShort_iff.mp hshort1
    rw [pow_succ'] at h1
    omega
  unfold simpleSplitEqM
  dsimp only
  split_ifs with hshort hl
  · refine ⟨by dsimp; omega, by simp, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf; exact ⟨isKShort_iff.mpr hshort, hspec⟩
    · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact TypedEquiv.refl _
  · set B := 16 ^ k
    have hB : 0 < B := by positivity
    set q := e.len / B
    have hq_le : q ≤ 32 := (Nat.div_le_iff_le_mul_add_pred hB).mpr (by omega)
    have hqB_eq : q * B = e.len := by
      have hdm := Nat.div_add_mod e.len B
      rw [mul_comm] at hdm
      dsimp only [q, B] at hdm hl ⊢
      omega
    have hg := gridSquaresM_spec e hspec q (by dsimp only [B] at hqB_eq; omega)
    rcases hg with ⟨ht, hlen, hks, hsound, hcov⟩
    refine ⟨?_, ?_, hks, typedEquiv_of_cover_single hsound ?_⟩
    · rw [ht]; have : q * q ≤ 1024 := by nlinarith
      have : 1 ≤ max k 1 := le_max_right k 1
      nlinarith
    · rw [hlen]; nlinarith
    · intro u v hu hv
      have hqB_eq' : q * 16 ^ k = e.len := hqB_eq
      exact hcov u v (by omega) (by omega)
  · set B := 16 ^ k
    have hB : 0 < B := by positivity
    set q := e.len / B
    set l := e.len % B
    have hk : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      have hl0 : l = 0 := by simp [l, B, hk', Nat.mod_one]
      exact hl hl0
    have hlong : 2 * B < e.len := Nat.lt_of_not_ge hshort
    have hq_le : q ≤ 32 := (Nat.div_le_iff_le_mul_add_pred hB).mpr (by omega)
    have hqB : q * B ≤ e.len := by rw [mul_comm]; exact Nat.mul_div_le e.len B
    have hqB_add : q * B + l = e.len := by rw [mul_comm]; exact Nat.div_add_mod e.len B
    have hl_lt : l < B := Nat.mod_lt e.len hB
    have hg := gridSquaresM_spec e hspec q hqB
    rcases hg with ⟨hgt, hglen, hgks, hgsound, hgcov⟩
    have hbot_all : ∀ z : Fin q,
        (bottomStripEqM k e q z.val hk hlong rfl z.isLt).time = k + 1 ∧
        IsKShort k (bottomStripEqM k e q z.val hk hlong rfl z.isLt).ret ∧
        IsKSpecialEq k (bottomStripEqM k e q z.val hk hlong rfl z.isLt).ret := fun z =>
      let hs := bottomStripEqM_spec e q z.val hk hlong rfl z.isLt
      ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hright_all : ∀ z : Fin q,
        (rightStripEqM k e q z.val hk hlong rfl z.isLt).time = k + 1 ∧
        IsKShort k (rightStripEqM k e q z.val hk hlong rfl z.isLt).ret ∧
        IsKSpecialEq k (rightStripEqM k e q z.val hk hlong rfl z.isLt).ret := fun z =>
      let hs := rightStripEqM_spec e q z.val hk hlong rfl z.isLt
      ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hbot_time : (sequenceTimeM ((List.finRange q).map fun z =>
        bottomStripEqM k e q z.val hk hlong rfl z.isLt)).time = q * (k + 1) := by
      rw [sequenceTimeM_time, List.map_map]
      have hconst : ((List.finRange q).map (TimeM.time ∘ fun z : Fin q =>
          bottomStripEqM k e q z.val hk hlong rfl z.isLt)) =
          List.replicate q (k + 1) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate,
            Function.comp_apply]
          exact (hbot_all ⟨i, by simpa using hi1⟩).1
      rw [hconst, List.sum_replicate, smul_eq_mul]
    have hright_time : (sequenceTimeM ((List.finRange q).map fun z =>
        rightStripEqM k e q z.val hk hlong rfl z.isLt)).time = q * (k + 1) := by
      rw [sequenceTimeM_time, List.map_map]
      have hconst : ((List.finRange q).map (TimeM.time ∘ fun z : Fin q =>
          rightStripEqM k e q z.val hk hlong rfl z.isLt)) =
          List.replicate q (k + 1) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate,
            Function.comp_apply]
          exact (hright_all ⟨i, by simpa using hi1⟩).1
      rw [hconst, List.sum_replicate, smul_eq_mul]
    have hcorner_ks : IsKShort k (e.subSquare (q * B) (q * B) l false false
        (Nat.pos_of_ne_zero hl) (by omega) (by omega)) ∧
        IsKSpecialEq k (e.subSquare (q * B) (q * B) l false false
        (Nat.pos_of_ne_zero hl) (by omega) (by omega)) := by
      refine ⟨isKShort_iff.mpr (by simp; omega), isKSpecialEq_iff.mpr ?_⟩
      rcases isKSpecialEq_iff.mp hspec with ⟨hr1, hc1, hr2, hc2⟩
      have hqB_lt : q * 16 ^ k < e.len := by dsimp only [B, l] at hqB_add hl; omega
      simp only [TypedEquation.subSquare_r₁, TypedEquation.subSquare_c₁,
        TypedEquation.subSquare_r₂, TypedEquation.subSquare_c₂, Bool.false_eq_true, ↓reduceIte]
      exact ⟨isKSpecial_shiftBy_mul_pow e.r₁_bound hqB_lt hr1,
        isKSpecial_shiftBy_mul_pow e.c₁_bound hqB_lt hc1,
        isKSpecial_shiftBy_mul_pow e.r₂_bound hqB_lt hr2,
        isKSpecial_shiftBy_mul_pow e.c₂_bound hqB_lt hc2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      rw [hgt, hbot_time, hright_time]
      have hqq : q * q ≤ 1024 := by nlinarith
      have hqk : q * (k + 1) ≤ 32 * (k + 1) := Nat.mul_le_mul_right _ hq_le
      have hmax : max k 1 = k := Nat.max_eq_left hk
      rw [hmax]
      omega
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_cons,
        sequenceTimeM_ret, List.length_map, List.length_finRange]
      rw [hglen]
      have hq_eq : e.len / 16 ^ k = q := rfl
      rw [hq_eq]
      nlinarith
    · intro f hf
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_cons,
        sequenceTimeM_ret, List.mem_map, List.mem_finRange, true_and] at hf
      rcases hf with hfg | rfl | ⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨z, rfl⟩, rfl⟩
      · exact hgks f hfg
      · exact hcorner_ks
      · exact ⟨(hbot_all z).2.1, (hbot_all z).2.2⟩
      · exact ⟨(hright_all z).2.1, (hright_all z).2.2⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine typedEquiv_of_cover_single ?_ ?_
      · intro f hf p q' hpq
        simp only [List.mem_append, List.mem_cons, sequenceTimeM_ret, List.mem_map,
          List.mem_finRange, true_and] at hf
        rcases hf with hfg | rfl | ⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨z, rfl⟩, rfl⟩
        · exact hgsound f hfg p q' hpq
        · exact e.subSquare_pairs_imp _ _ _ _ _ _ _ _ hpq
        · exact (bottomStripEqM_spec e q z.val hk hlong rfl z.isLt).2.2.2.1 p q' hpq
        · exact (rightStripEqM_spec e q z.val hk hlong rfl z.isLt).2.2.2.1 p q' hpq
      · intro u v hu hv
        by_cases huq : u < q * B
        · by_cases hvq : v < q * B
          · obtain ⟨f, hfg, hfp⟩ := hgcov u v huq hvq
            exact ⟨f, List.mem_append_left _ hfg, hfp⟩
          · have hz_lt : u / B < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            let z : Fin q := ⟨u / B, hz_lt⟩
            have hu1 : z.val * B ≤ u := by rw [mul_comm]; exact Nat.mul_div_le u B
            have hu2 : u < (z.val + 1) * B := by
              have hdm := Nat.div_add_mod u B
              have hml := Nat.mod_lt u hB
              have : (z.val + 1) * B = B * (u / B) + B := by dsimp [z]; ring
              omega
            refine ⟨(rightStripEqM k e q z.val hk hlong rfl z.isLt).ret, ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons, sequenceTimeM_ret, List.mem_map,
                List.mem_finRange, true_and]
              exact Or.inr (Or.inr (Or.inr ⟨_, ⟨z, rfl⟩, rfl⟩))
            · exact (rightStripEqM_spec e q z.val hk hlong rfl z.isLt).2.2.2.2
                u v hu1 hu2 (by dsimp only [B] at hvq; omega) hv
        · by_cases hvq : v < q * B
          · have hz_lt : v / B < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            let z : Fin q := ⟨v / B, hz_lt⟩
            have hv1 : z.val * B ≤ v := by rw [mul_comm]; exact Nat.mul_div_le v B
            have hv2 : v < (z.val + 1) * B := by
              have hdm := Nat.div_add_mod v B
              have hml := Nat.mod_lt v hB
              have : (z.val + 1) * B = B * (v / B) + B := by dsimp [z]; ring
              omega
            refine ⟨(bottomStripEqM k e q z.val hk hlong rfl z.isLt).ret, ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons, sequenceTimeM_ret, List.mem_map,
                List.mem_finRange, true_and]
              exact Or.inr (Or.inr (Or.inl ⟨_, ⟨z, rfl⟩, rfl⟩))
            · exact (bottomStripEqM_spec e q z.val hk hlong rfl z.isLt).2.2.2.2
                u v (by dsimp only [B] at huq; omega) hu hv1 hv2
          · refine ⟨e.subSquare (q * B) (q * B) l false false (Nat.pos_of_ne_zero hl)
              (by omega) (by omega), ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons]
              exact Or.inr (Or.inl rfl)
            · exact e.subSquare_covers (q * B) (q * B) l false false _ _ _
                (by omega) (by omega) (by omega) (by omega)

/-- **Lemma 9 (`lemma:simplesplit`, `main.tex:640-642`)**: given any list `E` of `k`-special and
`(k + 1)`-short equations, `simpleSplitM k E` builds an equivalent `k`-special and `k`-short
system `F'` of size `≤ 1089 |E|` in at most `1153 * max k 1 * |E|` elementary steps
(hence `O(k |E|)` for `k > 0`, and `O(|E|)` at `k = 0`). -/
theorem lemma_simplesplit {m n : ℕ} (k : ℕ) (E : List (TypedEquation m n))
    (hspec : ∀ e ∈ E, IsKSpecialEq k e) (hshort1 : ∀ e ∈ E, IsKShort (k + 1) e) :
    let res := simpleSplitM k E
    res.time ≤ 1153 * max k 1 * E.length ∧
    res.ret.length ≤ 1089 * E.length ∧
    SysIsKSpecial k res.ret.toFinset ∧
    SysIsKShort k res.ret.toFinset ∧
    TypedEquiv res.ret.toFinset E.toFinset := by
  induction E with
  | nil =>
    refine ⟨by simp [simpleSplitM, TimeM.time_pure], by simp [simpleSplitM, TimeM.ret_pure],
      sysIsKSpecial_iff.mpr (by simp [simpleSplitM, TimeM.ret_pure]),
      sysIsKShort_iff.mpr (by simp [simpleSplitM, TimeM.ret_pure]), ?_⟩
    simp only [simpleSplitM, TimeM.ret_pure, List.toFinset_nil]
    exact TypedEquiv.refl _
  | cons e es ih =>
    have he := simpleSplitEqM_spec (hspec e List.mem_cons_self) (hshort1 e List.mem_cons_self)
    have hes := ih (fun x hx => hspec x (List.mem_cons_of_mem e hx))
      (fun x hx => hshort1 x (List.mem_cons_of_mem e hx))
    rcases he with ⟨ht1, hl1, hks1, heq1⟩
    rcases hes with ⟨ht2, hl2, hsp2, hsh2, heq2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [simpleSplitM, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
      have hmul : 1153 * max k 1 * (es.length + 1) =
          1153 * max k 1 + 1153 * max k 1 * es.length := by ring
      omega
    · simp only [simpleSplitM, TimeM.ret_bind, TimeM.ret_pure, List.length_append,
        List.length_cons]
      omega
    · rw [sysIsKSpecial_iff]
      intro f hf
      simp only [simpleSplitM, TimeM.ret_bind, TimeM.ret_pure, List.mem_toFinset,
        List.mem_append] at hf
      rcases hf with hf1 | hf2
      · exact (hks1 f hf1).2
      · exact (sysIsKSpecial_iff.mp hsp2) f (List.mem_toFinset.mpr hf2)
    · rw [sysIsKShort_iff]
      intro f hf
      simp only [simpleSplitM, TimeM.ret_bind, TimeM.ret_pure, List.mem_toFinset,
        List.mem_append] at hf
      rcases hf with hf1 | hf2
      · exact (hks1 f hf1).1
      · exact (sysIsKShort_iff.mp hsh2) f (List.mem_toFinset.mpr hf2)
    · simp only [simpleSplitM, TimeM.ret_bind, TimeM.ret_pure, List.toFinset_append,
        List.toFinset_cons]
      have hrhs : insert e es.toFinset = {e} ∪ es.toFinset := by ext x; simp
      rw [hrhs]
      exact heq1.union heq2

end Papers.arxiv_2608_13408
