module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Andrenšek, "Zero Cancellation and
   Equation Structure in Kiselman's Semigroup", arXiv:2604.22007v1,
   https://arxiv.org/abs/2604.22007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22007.Preliminaries

/-!
# The Zero Cancellation Theorem in Kiselman's Semigroup $K_n$

Formalization of Section 4 and the Section 2 Zero Cancellation statement of Luka Andrenšek,
*Zero Cancellation and Equation Structure in Kiselman's Semigroup* (`arXiv:2604.22007v1`), on
`KiselmanMonoid (Fin n)` and `FreeMonoid (Fin n)`. All declarations in this file live in
`namespace Papers.arxiv_2604_22007`.

## Main declarations

* `IsQuasiSubword`, `isQuasiSubword_def`, `isQuasiSubword_iff`, `IsQuasiSubword.refl`,
  `IsQuasiSubword.trans`, `IsQuasiSubword.antisymm`, `IsQuasiSubword.mem_toList`,
  `IsQuasiSubword.mem_wordSet`: the scattered-subword (quasi-subword) partial order
  $\mathbf{v} \le \mathbf{w}$ on `FreeMonoid α`.
* `isQuasiSubword_can`, `mem_toList_of_mem_toList_can`: canonical reduction produces a
  quasi-subword and introduces no new letters.
* `exists_isQuasiSubword_can_mul_zero_mul`: canonical form of $\mathbf{w} \mathbf{a}_1 \mathbf{u}$
  preserves the prefix $\mathbf{w} \mathbf{a}_1$ when
  $\mathbf{w}, \mathbf{u} \in W(\{\mathbf{a}_2, \dots, \mathbf{a}_n\})$ and $\mathbf{w}$ is
  canonical.
* `exists_eq_mul_zero_mul_of_can_mul_eq`: canonical prefix extraction before $\mathbf{a}_1$ from
  $\mathrm{can}(\mathbf{w} \mathbf{u}) = \mathbf{v}_1 \mathbf{a}_1 \mathbf{v}_2$.
* `eq_zeroWord_of_can_mul_eq_zeroWord`: word-level right zero cancellation
  $\mathrm{can}(\mathbf{w} \mathbf{u}) = \mathbf{f} \implies \mathbf{w} = \mathbf{f}$ for canonical
  $\mathbf{w}$ and $\mathbf{u} \in W(\{\mathbf{a}_2, \dots, \mathbf{a}_n\})$.
* `zero_cancel_right`, `zero_cancel_right_of_mem_tailSubmonoid`, `zero_cancel_left`,
  `zero_cancellation`: the **Zero Cancellation Theorem** in `KiselmanMonoid (Fin n)`.
* `eq_zeroElem_of_mul_of_eq`, `eq_zeroElem_of_of_mul_eq`, `eq_zeroElem_of_mul_of_or_of_mul_eq`,
  `zero_cancel_both`: single-generator and two-sided zero cancellation corollaries.
* `eq_zeroElem_of_exists_mul_of_eq`, `eq_zeroElem_iff_exists_mul_of_eq`,
  `not_forall_eq_zeroElem_iff_exists_mul_of_eq_fin_one`: characterization of the zero element via
  right multiplication by a tail generator for $n \ge 2$, together with the $n = 1$ boundary-case
  witness.

## Source correspondence

* `sn-article-zero.tex`, Section 2 (line 183) and Theorem 4.1
  (lines 477–483, 629–653): `zero_cancel_right`, `zero_cancel_right_of_mem_tailSubmonoid`,
  `zero_cancel_left`, `zero_cancellation`.
* `sn-article-zero.tex`, Definition 4.2 (lines 490–500):
  `IsQuasiSubword`, `isQuasiSubword_iff`, `IsQuasiSubword.refl`, `IsQuasiSubword.trans`,
  `IsQuasiSubword.antisymm`, `IsQuasiSubword.mem_toList`.
* `sn-article-zero.tex`, Lemma 4.3 (lines 501–512) and Remark 4.4
  (lines 514–519): `isQuasiSubword_can`, `mem_toList_of_mem_toList_can`.
* `sn-article-zero.tex`, Lemma 4.5 (lines 525–573):
  `exists_isQuasiSubword_can_mul_zero_mul`.
* `sn-article-zero.tex`, Theorem 4.6 (lines 578–606):
  `exists_eq_mul_zero_mul_of_can_mul_eq`.
* `sn-article-zero.tex`, Theorem 4.7 (lines 608–626):
  `eq_zeroWord_of_can_mul_eq_zeroWord`.
* `sn-article-zero.tex`, Corollary 4.8 (lines 655–664):
  `eq_zeroElem_of_mul_of_eq`, `eq_zeroElem_of_of_mul_eq`, `eq_zeroElem_of_mul_of_or_of_mul_eq`.
* `sn-article-zero.tex`, Corollary 4.9 (lines 666–678):
  `zero_cancel_both`.
* `sn-article-zero.tex`, Corollary 4.10 (lines 688–697):
  `eq_zeroElem_of_exists_mul_of_eq`, `eq_zeroElem_iff_exists_mul_of_eq`,
  `not_forall_eq_zeroElem_iff_exists_mul_of_eq_fin_one`.

## Formalization notes

* **Boundary-case note at $n = 1$ in Corollary 4.10**
  (`sn-article-zero.tex`, lines 688–691, under the paper's standing
  assumption $n \ge 1$ from line 123): the corollary states that for $x \in K_n$, $x = f$ if and
  only if $x a_k = f$ for some $k \in \{2, 3, \dots, n\}$. While the reverse implication holds for
  all $n$ (`eq_zeroElem_of_exists_mul_of_eq`), at $n = 1$ the index set $\{2, \dots, n\}$
  (`tailFinset 1`) is empty, so $x = f = \mathrm{zeroElem}(\mathrm{Fin}\; 1)$ satisfies the
  left-hand side while the existential right-hand side is false
  (`not_forall_eq_zeroElem_iff_exists_mul_of_eq_fin_one`). The biconditional holds for all
  $n \ge 2$ (`eq_zeroElem_iff_exists_mul_of_eq`).
-/

public section

namespace Papers.arxiv_2604_22007

open PaperLib KiselmanMonoid

open scoped List

/-! ### Quasi-Subwords and Canonical Reduction -/

section QuasiSubwords

/-- Scattered-subword (**quasi-subword**) relation $\mathbf{v} \le \mathbf{w}$ on `FreeMonoid α`,
defined via `List.Sublist` on underlying letter lists. -/
@[expose]
def IsQuasiSubword {α : Type*} (v w : FreeMonoid α) : Prop :=
  v.toList <+ w.toList

/-- Definitional unfolding of `IsQuasiSubword`. -/
theorem isQuasiSubword_def {α : Type*} (v w : FreeMonoid α) :
    IsQuasiSubword v w = (v.toList <+ w.toList) := rfl

@[simp, grind =]
theorem isQuasiSubword_iff {α : Type*} {v w : FreeMonoid α} :
    IsQuasiSubword v w ↔ v.toList <+ w.toList := Iff.rfl

/-- Reflexivity $\wq \le \wq$ of `IsQuasiSubword`. -/
theorem IsQuasiSubword.refl {α : Type*} (w : FreeMonoid α) : IsQuasiSubword w w :=
  List.Sublist.refl _

/-- Transitivity of `IsQuasiSubword`. -/
theorem IsQuasiSubword.trans {α : Type*} {u v w : FreeMonoid α}
    (huv : IsQuasiSubword u v) (hvw : IsQuasiSubword v w) : IsQuasiSubword u w :=
  List.Sublist.trans huv hvw

/-- Antisymmetry of `IsQuasiSubword`. -/
theorem IsQuasiSubword.antisymm {α : Type*} {v w : FreeMonoid α}
    (hvw : IsQuasiSubword v w) (hwv : IsQuasiSubword w v) : v = w :=
  FreeMonoid.ext (List.Sublist.antisymm hvw hwv)

/-- Every letter occurring in a quasi-subword `v` of `w` occurs in `w`. -/
theorem IsQuasiSubword.mem_toList {α : Type*} {v w : FreeMonoid α}
    (h : IsQuasiSubword v w) {a : α} (ha : a ∈ v.toList) : a ∈ w.toList :=
  h.subset ha

/-- Quasi-subwords inherit membership in restricted-alphabet word sets `wordSet S`. -/
theorem IsQuasiSubword.mem_wordSet {α : Type*} {S : Set α} {v w : FreeMonoid α}
    (h : IsQuasiSubword v w) (hw : w ∈ wordSet S) : v ∈ wordSet S :=
  mem_wordSet_iff.mpr fun a ha ↦ mem_wordSet_iff.mp hw a (h.mem_toList ha)

/-- For every word `w : FreeMonoid (Fin n)`, `can w` is a quasi-subword of `w`. -/
theorem isQuasiSubword_can {n : ℕ} (w : FreeMonoid (Fin n)) :
    IsQuasiSubword (can w) w :=
  isQuasiSubword_iff.mpr (can_sublist w)

/-- If a letter `i : Fin n` occurs in `can w`, then `i` occurs in `w`. -/
theorem mem_toList_of_mem_toList_can {n : ℕ} {w : FreeMonoid (Fin n)} {i : Fin n}
    (h : i ∈ (can w).toList) : i ∈ w.toList :=
  (isQuasiSubword_can w).mem_toList h

end QuasiSubwords

/-! ### Canonical Prefix Preservation Before $a_1$ and Word-Level Zero Cancellation -/

section PrefixPreservationAndWordZeroCancel

/-- Canonical form of `w * FreeMonoid.of 0 * u`: if `w, u ∈ wordSet (tailFinset n)` and `w` is
canonical, then `can (w * FreeMonoid.of 0 * u) = w * FreeMonoid.of 0 * u'` for some quasi-subword
`u'` of `u`. -/
theorem exists_isQuasiSubword_can_mul_zero_mul {n : ℕ} [NeZero n] {w u : FreeMonoid (Fin n)}
    (hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)))
    (hu_mem : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hw : IsCanonicalWord w) :
    ∃ u' : FreeMonoid (Fin n),
      IsQuasiSubword u' u ∧ can (w * FreeMonoid.of 0 * u) = w * FreeMonoid.of 0 * u' := by
  let _ : OrderBot (Fin n) := { bot := 0, bot_le := fun i ↦ Fin.le_def.mpr (Nat.zero_le i.1) }
  rcases exists_sublist_can_mul_bot_mul hw
      (mem_wordSet_tailFinset_iff.mp hw_mem)
      (mem_wordSet_tailFinset_iff.mp hu_mem) with ⟨u', hu', hcan⟩
  exact ⟨u', isQuasiSubword_iff.mpr hu', hcan⟩

/-- Canonical prefix extraction before `0 : Fin n`: if `w : FreeMonoid (Fin n)` is canonical,
`u, v₁, v₂ ∈ wordSet (tailFinset n)`, and `can (w * u) = v₁ * FreeMonoid.of 0 * v₂`, then
`w = v₁ * FreeMonoid.of 0 * v'` for some `v' ∈ wordSet (tailFinset n)`. -/
theorem exists_eq_mul_zero_mul_of_can_mul_eq {n : ℕ} [NeZero n]
    {w u v₁ v₂ : FreeMonoid (Fin n)}
    (hw : IsCanonicalWord w)
    (hu : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hv₁ : v₁ ∈ wordSet (tailFinset n : Set (Fin n)))
    (_hv₂ : v₂ ∈ wordSet (tailFinset n : Set (Fin n)))
    (hcan : can (w * u) = v₁ * FreeMonoid.of 0 * v₂) :
    ∃ v' ∈ wordSet (tailFinset n : Set (Fin n)), w = v₁ * FreeMonoid.of 0 * v' := by
  have h0_can : (0 : Fin n) ∈ (can (w * u)).toList := by
    rw [hcan]
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  have h0_wu : (0 : Fin n) ∈ (w * u).toList := mem_toList_of_mem_toList_can h0_can
  have h0_w : (0 : Fin n) ∈ w.toList := by
    rw [FreeMonoid.toList_mul, List.mem_append] at h0_wu
    exact h0_wu.resolve_right (mem_wordSet_tailFinset_iff.mp hu)
  rcases exists_eq_mul_zero_mul_of_isCanonicalWord_of_mem hw h0_w with
    ⟨w₁, w₂, hw₁_mem, hw₂_mem, hw₁_can, _, rfl⟩
  have hw₂u_mem : w₂ * u ∈ wordSet (tailFinset n : Set (Fin n)) :=
    mul_mem_wordSet_iff.mpr ⟨hw₂_mem, hu⟩
  rcases exists_isQuasiSubword_can_mul_zero_mul hw₁_mem hw₂u_mem hw₁_can with ⟨u', _, hcan'⟩
  have heq : w₁ * FreeMonoid.of 0 * u' = v₁ * FreeMonoid.of 0 * v₂ := by
    simpa only [mul_assoc] using hcan'.symm.trans (by simpa only [mul_assoc] using hcan)
  have hw₁_eq : w₁ = v₁ := ((mul_zero_mul_eq_iff hw₁_mem hv₁).mp heq).1
  exact ⟨w₂, hw₂_mem, by rw [hw₁_eq]⟩

/-- Word-level right zero cancellation: if `w : FreeMonoid (Fin n)` is canonical,
`u ∈ wordSet (tailFinset n)`, and `can (w * u) = zeroWord (Fin n)`, then `w = zeroWord (Fin n)`. -/
theorem eq_zeroWord_of_can_mul_eq_zeroWord {n : ℕ} {w u : FreeMonoid (Fin n)}
    (hw : IsCanonicalWord w)
    (hu : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hcan : can (w * u) = zeroWord (Fin n)) :
    w = zeroWord (Fin n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hw1 : w = 1 :=
      FreeMonoid.ext (List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ isEmptyElim a)
    have hz1 : zeroWord (Fin 0) = 1 :=
      FreeMonoid.ext (List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ isEmptyElim a)
    exact hw1.trans hz1.symm
  · have _ : NeZero n := ⟨hn⟩
    have hv₁ : idemWord (tailFinset n) ∈ wordSet (tailFinset n : Set (Fin n)) :=
      idemWord_mem_wordSet subset_rfl
    have hv₂ : (1 : FreeMonoid (Fin n)) ∈ wordSet (tailFinset n : Set (Fin n)) :=
      one_mem_wordSet _
    have hcan' : can (w * u) = idemWord (tailFinset n) * FreeMonoid.of 0 * 1 := by
      rw [mul_one, idemWord_tailFinset_mul_of_zero]
      exact hcan
    rcases exists_eq_mul_zero_mul_of_can_mul_eq hw hu hv₁ hv₂ hcan' with ⟨v', _, hw_eq⟩
    rw [idemWord_tailFinset_mul_of_zero] at hw_eq
    have hv'1 : v' = 1 :=
      (isCanonicalWord_zeroWord_mul_iff_fin v').mp (hw_eq ▸ hw)
    rw [hw_eq, hv'1, mul_one]

end PrefixPreservationAndWordZeroCancel

/-! ### The Zero Cancellation Theorem and Corollaries -/

section ZeroCancellationTheorem

/-- **Zero Cancellation Theorem (right cancellation)**: if `x * y = zeroElem (Fin n)` in
`KiselmanMonoid (Fin n)` and `y.content ⊆ tailFinset n`, then `x = zeroElem (Fin n)`. -/
theorem zero_cancel_right {n : ℕ} {x y : KiselmanMonoid (Fin n)}
    (hxy : x * y = zeroElem (Fin n)) (hy : y.content ⊆ tailFinset n) :
    x = zeroElem (Fin n) := by
  have hy_mem : y.toCanonicalWord ∈ wordSet (tailFinset n : Set (Fin n)) :=
    mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp (mem_tailSubmonoid_iff_subset.mpr hy)
  have hmk : mk (x.toCanonicalWord * y.toCanonicalWord) = mk (zeroWord (Fin n)) := by
    rw [map_mul, mk_toCanonicalWord, mk_toCanonicalWord, mk_zeroWord]
    exact hxy
  have hcan : can (x.toCanonicalWord * y.toCanonicalWord) = zeroWord (Fin n) :=
    (mk_eq_mk_iff_can_eq.mp hmk).trans can_zeroWord
  have hw : x.toCanonicalWord = (zeroElem (Fin n)).toCanonicalWord := by
    rw [toCanonicalWord_zeroElem]
    exact eq_zeroWord_of_can_mul_eq_zeroWord (isCanonicalWord_toCanonicalWord x) hy_mem hcan
  exact eq_of_toCanonicalWord_eq hw

/-- Submonoid formulation of right zero cancellation: if `y ∈ tailSubmonoid n` and
`x * y = zeroElem (Fin n)`, then `x = zeroElem (Fin n)`. -/
theorem zero_cancel_right_of_mem_tailSubmonoid {n : ℕ} {x y : KiselmanMonoid (Fin n)}
    (hy : y ∈ tailSubmonoid n) (hxy : x * y = zeroElem (Fin n)) :
    x = zeroElem (Fin n) :=
  zero_cancel_right hxy (mem_tailSubmonoid_iff_subset.mp hy)

/-- **Zero Cancellation Theorem (left cancellation)**: if `x * y = zeroElem (Fin n)` in
`KiselmanMonoid (Fin n)` and `x.content ⊆ initFinset n`, then `y = zeroElem (Fin n)`. -/
theorem zero_cancel_left {n : ℕ} {x y : KiselmanMonoid (Fin n)}
    (hxy : x * y = zeroElem (Fin n)) (hx : x.content ⊆ initFinset n) :
    y = zeroElem (Fin n) := by
  let x' := (finAntiEquiv n x).unop
  let y' := (finAntiEquiv n y).unop
  have hx' : x'.content ⊆ tailFinset n := by
    intro j hj
    rw [show x'.content = x.content.map ⟨Fin.rev, Fin.rev_injective⟩ from
      content_unop_finAntiEquiv n x] at hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact rev_mem_tailFinset_iff_mem_initFinset.mpr (hx hi)
  have hy'x' : y' * x' = zeroElem (Fin n) := by
    calc
      y' * x' = (finAntiEquiv n (x * y)).unop := (unop_finAntiEquiv_mul n x y).symm
      _ = (finAntiEquiv n (zeroElem (Fin n))).unop := by rw [hxy]
      _ = zeroElem (Fin n) := finAntiEquiv_fixes_zeroElem n
  have hy' : y' = zeroElem (Fin n) := zero_cancel_right hy'x' hx'
  calc
    y = (finAntiEquiv n y').unop := (unop_finAntiEquiv_unop_finAntiEquiv n y).symm
    _ = (finAntiEquiv n (zeroElem (Fin n))).unop := by rw [hy']
    _ = zeroElem (Fin n) := finAntiEquiv_fixes_zeroElem n

/-- Combined **Zero Cancellation Theorem** on `KiselmanMonoid (Fin n)`: whenever
`x * y = zeroElem (Fin n)`, `y.content ⊆ tailFinset n` implies `x = zeroElem (Fin n)` and
`x.content ⊆ initFinset n` implies `y = zeroElem (Fin n)`. -/
theorem zero_cancellation {n : ℕ} {x y : KiselmanMonoid (Fin n)}
    (hxy : x * y = zeroElem (Fin n)) :
    (y.content ⊆ tailFinset n → x = zeroElem (Fin n)) ∧
    (x.content ⊆ initFinset n → y = zeroElem (Fin n)) :=
  ⟨zero_cancel_right hxy, zero_cancel_left hxy⟩

/-- Right zero cancellation for a single tail generator `k ∈ tailFinset n`:
`x * of k = zeroElem (Fin n)` implies `x = zeroElem (Fin n)`. -/
theorem eq_zeroElem_of_mul_of_eq {n : ℕ} {x : KiselmanMonoid (Fin n)} {k : Fin n}
    (hk : k ∈ tailFinset n) (h : x * of k = zeroElem (Fin n)) :
    x = zeroElem (Fin n) :=
  zero_cancel_right h (by rw [content_of, Finset.singleton_subset_iff]; exact hk)

/-- Left zero cancellation for a single initial generator `l ∈ initFinset n`:
`of l * x = zeroElem (Fin n)` implies `x = zeroElem (Fin n)`. -/
theorem eq_zeroElem_of_of_mul_eq {n : ℕ} {x : KiselmanMonoid (Fin n)} {l : Fin n}
    (hl : l ∈ initFinset n) (h : of l * x = zeroElem (Fin n)) :
    x = zeroElem (Fin n) :=
  zero_cancel_left h (by rw [content_of, Finset.singleton_subset_iff]; exact hl)

/-- Combined single-generator zero cancellation: for `k ∈ tailFinset n` and `l ∈ initFinset n`,
either `x * of k = zeroElem (Fin n)` or `of l * x = zeroElem (Fin n)` implies
`x = zeroElem (Fin n)`. -/
theorem eq_zeroElem_of_mul_of_or_of_mul_eq {n : ℕ} {x : KiselmanMonoid (Fin n)} {k l : Fin n}
    (hk : k ∈ tailFinset n) (hl : l ∈ initFinset n)
    (h : x * of k = zeroElem (Fin n) ∨ of l * x = zeroElem (Fin n)) :
    x = zeroElem (Fin n) :=
  h.elim (eq_zeroElem_of_mul_of_eq hk) (eq_zeroElem_of_of_mul_eq hl)

/-- Two-sided zero cancellation: if `x.content ⊆ initFinset n`, `z.content ⊆ tailFinset n`, and
`x * y * z = zeroElem (Fin n)`, then `y = zeroElem (Fin n)`. -/
theorem zero_cancel_both {n : ℕ} {x y z : KiselmanMonoid (Fin n)}
    (hx : x.content ⊆ initFinset n) (hz : z.content ⊆ tailFinset n)
    (hxyz : x * y * z = zeroElem (Fin n)) :
    y = zeroElem (Fin n) :=
  zero_cancel_left (zero_cancel_right hxyz hz) hx

/-- Unconditional converse of the tail-generator zero characterization: if `x * of k = zeroElem`
for some `k ∈ tailFinset n`, then `x = zeroElem (Fin n)`. -/
theorem eq_zeroElem_of_exists_mul_of_eq {n : ℕ} {x : KiselmanMonoid (Fin n)}
    (h : ∃ k ∈ tailFinset n, x * of k = zeroElem (Fin n)) :
    x = zeroElem (Fin n) := by
  rcases h with ⟨k, hk, hx⟩
  exact eq_zeroElem_of_mul_of_eq hk hx

/-- For `2 ≤ n`, an element `x : KiselmanMonoid (Fin n)` equals `zeroElem (Fin n)` if and only if
`x * of k = zeroElem (Fin n)` for some `k ∈ tailFinset n`. -/
theorem eq_zeroElem_iff_exists_mul_of_eq {n : ℕ} (hn : 2 ≤ n) (x : KiselmanMonoid (Fin n)) :
    x = zeroElem (Fin n) ↔ ∃ k ∈ tailFinset n, x * of k = zeroElem (Fin n) := by
  refine ⟨fun hx ↦ ⟨⟨1, hn⟩, mem_tailFinset_iff.mpr Nat.one_pos, ?_⟩,
    eq_zeroElem_of_exists_mul_of_eq⟩
  rw [hx, zeroElem_mul]

/-- Boundary-case witness at rank `n = 1`: because `tailFinset 1 = ∅`, the existential
characterization `x = zeroElem (Fin 1) ↔ ∃ k ∈ tailFinset 1, x * of k = zeroElem (Fin 1)` fails
at `x = zeroElem (Fin 1)`. -/
theorem not_forall_eq_zeroElem_iff_exists_mul_of_eq_fin_one :
    ¬ ∀ x : KiselmanMonoid (Fin 1),
      (x = zeroElem (Fin 1) ↔ ∃ k ∈ tailFinset 1, x * of k = zeroElem (Fin 1)) := by
  intro h
  rcases (h (zeroElem (Fin 1))).mp rfl with ⟨k, hk, _⟩
  have hk0 : (k : ℕ) = 0 := Nat.lt_one_iff.mp k.isLt
  have hpos : 0 < (k : ℕ) := mem_tailFinset_iff.mp hk
  omega

end ZeroCancellationTheorem

end Papers.arxiv_2604_22007
