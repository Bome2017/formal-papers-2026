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

public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_13408.Defs
public import Papers.arxiv_2608_13408.SpecialDigits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Maximum Spanning Forest Reduction: Lemma 6 (`lemma:MSF`) and Lemma 2 (`lemma:reduce`)

Formalizes the maximum spanning forest (MSF) reduction of typed square submatrix equation
systems from *Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408`):

* `IsMaxSpanningForestForType E F t`: `F` is a spanning forest of the type-`t` equation
  multigraph `G^t_{eq}(E)` maximizing total side length `∑ e ∈ F, e.len`, built directly on
  `Cslib.Multigraph.IsSpanningForest` from
  `CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest`.
* `msfForType E t`: canonical maximum spanning forest of `G^t_{eq}(E)` obtained via
  `Cslib.Multigraph.msf` with an injective order-reversing lexicographic key `maxKey`, proved
  to satisfy `IsMaxSpanningForestForType`.
* **Lemma 6 (`lemma:MSF`, `main.tex:516-525`)**: for any family `F : Fin 4 → Finset _` of
  maximum spanning forests of `G^t_{eq}(E)`, their union `⋃ t, F t` is equivalent to `E`
  (`lemma_MSF`), proved by lifting bottleneck paths in `G^t_{eq}(E)` to `G_{pos}`.
* **Lemma 2 (`lemma:reduce`, `main.tex:321-330`)**: `reduce E := ⋃ t, msfForType E t`
  produces a type-acyclic subset `reduce E ⊆ E` with `reduce E ≡ E`, preserving `k`-specialness
  and `k`-shortness, and satisfying `|reduce E| ≤ 4 (15/16)^{2k} m n` when `E` is `k`-special,
  with total input edges across the four type multigraphs equal to `|E|`.

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset Cslib.Multigraph

/-! ## Maximum Spanning Forests on Type-`t` Equation Multigraphs -/

/-- Lexicographic key on `TypedEquation m n` ordering larger side lengths first (via
`OrderDual ℕ`), with remaining coordinates breaking ties injectively. -/
private abbrev MaxKeyType :=
  ℕᵒᵈ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ Fin 4))))

private def maxKey {m n : ℕ} (e : TypedEquation m n) : MaxKeyType :=
  toLex (OrderDual.toDual e.len,
    toLex (e.r₁, toLex (e.c₁, toLex (e.r₂, toLex (e.c₂, e.corner)))))

private theorem maxKey_injective {m n : ℕ} :
    Function.Injective (maxKey (m := m) (n := n)) := by
  intro e₁ e₂ h
  simp only [maxKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rcases h with ⟨hlen, hr₁, hc₁, hr₂, hc₂, hcor⟩
  exact TypedEquation.ext hr₁ hc₁ hr₂ hc₂ (OrderDual.toDual.injective hlen) hcor

private theorem le_len_of_maxKey_le {m n : ℕ} {e f : TypedEquation m n}
    (h : maxKey f ≤ maxKey e) : e.len ≤ f.len := by
  have h1 : OrderDual.toDual f.len ≤ OrderDual.toDual e.len := by
    rw [Prod.Lex.le_iff] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  exact OrderDual.ofDual_le_ofDual.mpr h1

/-- `F` is a maximum spanning forest of the type-`t` equation multigraph `G^t_{eq}(E)`:
it is a spanning forest of `typeSlice E t` maximizing total equation length `∑ e ∈ F, e.len`
(`main.tex:516-519`). -/
def IsMaxSpanningForestForType {m n : ℕ} (E F : Finset (TypedEquation m n)) (t : Fin 4) : Prop :=
  IsSpanningForest typedEnds (typeSlice E t) F ∧
    ∀ F', IsSpanningForest typedEnds (typeSlice E t) F' →
      ∑ e ∈ F', e.len ≤ ∑ e ∈ F, e.len

/-- Characterization of `IsMaxSpanningForestForType`. -/
theorem isMaxSpanningForestForType_iff {m n : ℕ} {E F : Finset (TypedEquation m n)} {t : Fin 4} :
    IsMaxSpanningForestForType E F t ↔
      IsSpanningForest typedEnds (typeSlice E t) F ∧
        ∀ F', IsSpanningForest typedEnds (typeSlice E t) F' →
          ∑ e ∈ F', e.len ≤ ∑ e ∈ F, e.len := Iff.rfl

/-- Canonical maximum spanning forest of `G^t_{eq}(E)` computed via `Cslib.Multigraph.msf`. -/
noncomputable def msfForType {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    Finset (TypedEquation m n) :=
  msf typedEnds maxKey (typeSlice E t)

/-- `msfForType E t` is a subset of `typeSlice E t`. -/
theorem msfForType_subset_typeSlice {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    msfForType E t ⊆ typeSlice E t :=
  msf_subset (ends := typedEnds) (w := maxKey)

/-- `msfForType E t` is acyclic in `G^t_{eq}(E)`. -/
theorem isAcyclic_msfForType {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    IsAcyclic typedEnds (msfForType E t : Set (TypedEquation m n)) :=
  isAcyclic_msf (ends := typedEnds) (w := maxKey) maxKey_injective

/-- `msfForType E t` is a spanning forest of `typeSlice E t`. -/
theorem isSpanningForest_msfForType {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    IsSpanningForest typedEnds (typeSlice E t) (msfForType E t) :=
  isSpanningForest_msf (ends := typedEnds) (w := maxKey) maxKey_injective

/-! ### Exchange Lemma for Spanning Forests -/

private theorem mem_edgeCut_iff {V E : Type*} {ends : E → Sym2 V} {P : Set V} {e : E} :
    e ∈ (toGraph ends).edgeCut P ↔ ∃ u v, ends e = s(u, v) ∧ u ∈ P ∧ v ∉ P := by
  rw [Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨u, v, hlink, hu, hv⟩
    exact ⟨u, v, toGraph_isLink.mp hlink, hu, hv⟩
  · rintro ⟨u, v, hlink, hu, hv⟩
    exact ⟨u, v, toGraph_isLink.mpr hlink, hu, hv⟩

private theorem joins_cut_swap_isSpanningForest {V E : Type*} [DecidableEq E]
    {ends : E → Sym2 V} {S F : Finset E} {g e : E} {a b u v : V}
    (hF : IsSpanningForest ends S F)
    (hg : g ∈ F) (hge : ends g = s(a, b))
    (heS : e ∈ S) (hee : ends e = s(u, v))
    (hu : Joins ends (F.erase g : Set E) a u)
    (hv : ¬ Joins ends (F.erase g : Set E) a v) :
    IsSpanningForest ends S (insert e (F.erase g)) := by
  let Q : Set V := {z | Joins ends (F.erase g : Set E) a z}
  have hQ_closed : ∀ w ∈ F.erase g, ∀ x y, ends w = s(x, y) → (x ∈ Q ↔ y ∈ Q) := by
    intro w hw x y hxy
    have hw' : w ∈ (F.erase g : Set E) := hw
    exact ⟨fun hx => hx.trans (Joins.of_mem hw' hxy),
      fun hy => hy.trans (Joins.of_mem hw' (by rw [Sym2.eq_swap]; exact hxy))⟩
  have hnot_ab : ¬ Joins ends (F.erase g : Set E) a b := by
    have hfg : (F.erase g : Set E) = (F : Set E) \ {g} := by ext x; simp
    rw [hfg]
    exact isAcyclic_iff.mp hF.isAcyclic g hg a b hge
  have he_not_Fg : e ∉ F.erase g := by
    intro heFg
    exact hv ((hQ_closed e heFg u v hee).mp hu)
  have hvb : Joins ends (F.erase g : Set E) b v := by
    let R : Set V := {z | Joins ends (F.erase g : Set E) b z}
    have hQR : ∀ x y, Joins ends (F : Set E) x y → x ∈ Q ∪ R → y ∈ Q ∪ R := by
      intro x y hxy hx
      by_contra hy
      obtain ⟨w, hwF, hcut⟩ := hxy.exists_mem_edgeCut hx hy
      rw [mem_edgeCut_iff] at hcut
      rcases hcut with ⟨p, q, hpq, hp, hq⟩
      by_cases hwg : w = g
      · subst hwg
        rw [hge, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq (Or.inr (Joins.refl b))
        · exact hq (Or.inl (Joins.refl a))
      · have hwFg : w ∈ F.erase g := mem_erase.mpr ⟨hwg, hwF⟩
        have hstep : Joins ends (F.erase g : Set E) p q := Joins.of_mem hwFg hpq
        rcases hp with hpQ | hpR
        · exact hq (Or.inl (hpQ.trans hstep))
        · exact hq (Or.inr (hpR.trans hstep))
    have huvF : Joins ends (F : Set E) u v := hF.joins e heS u v hee
    rcases hQR u v huvF (Or.inl hu) with hvQ | hvR
    · exact absurd hvQ hv
    · exact hvR
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hxFg
    · exact heS
    · exact hF.subset (mem_of_mem_erase hxFg)
  · rw [isAcyclic_iff]
    intro f hf x y hxy
    have hf' : f ∈ insert e (F.erase g) := hf
    rcases mem_insert.mp hf' with rfl | hfFg
    · have hdiff : (↑(insert f (F.erase g)) : Set E) \ {f} = (F.erase g : Set E) := by
        ext z
        simp only [Set.mem_sdiff, mem_coe, mem_insert, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hz, hne⟩
          · exact absurd rfl hne
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, fun hzf => he_not_Fg (hzf ▸ hz)⟩
      rw [hdiff]
      rw [hee, Sym2.eq_iff] at hxy
      intro hj
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv (hu.trans hj)
      · exact hv (hu.trans hj.symm)
    · have hsub : (↑(insert e (F.erase g)) : Set E) \ {f} ⊆
          insert e ((F.erase g : Set E) \ {f}) := by
        intro z hz
        simp only [Set.mem_sdiff, mem_coe, mem_insert, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hz ⊢
        rcases hz with ⟨rfl | hzFg, hzf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzFg, hzf⟩
      intro hj
      have hj' := hj.mono hsub
      rw [joins_insert_iff] at hj'
      rcases hj' with hno | ⟨p, q, hpq, hxp, hqy⟩
      · have hsubF : ((F.erase g : Set E) \ {f}) ⊆ (F : Set E) \ {f} := by
          intro z ⟨hzFg, hzf⟩; exact ⟨mem_of_mem_erase hzFg, hzf⟩
        exact isAcyclic_iff.mp hF.isAcyclic f (mem_of_mem_erase hfFg) x y hxy (hno.mono hsubF)
      · have hxp' : Joins ends (F.erase g : Set E) x p := hxp.mono Set.sdiff_subset
        have hqy' : Joins ends (F.erase g : Set E) q y := hqy.mono Set.sdiff_subset
        have hx_iff : x ∈ Q ↔ p ∈ Q := ⟨fun hx => hx.trans hxp', fun hp => hp.trans hxp'.symm⟩
        have hy_iff : y ∈ Q ↔ q ∈ Q := ⟨fun hy => hy.trans hqy'.symm, fun hq => hq.trans hqy'⟩
        have hxy_iff : x ∈ Q ↔ y ∈ Q := hQ_closed f hfFg x y hxy
        rw [hee, Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv (hy_iff.mp (hxy_iff.mp (hx_iff.mpr hu)))
        · exact hv (hx_iff.mp (hxy_iff.mpr (hy_iff.mpr hu)))
  · intro w hwS x y hxy
    have hjoinF : Joins ends (F : Set E) x y := hF.joins w hwS x y hxy
    refine hjoinF.of_forall fun z hzF p q hpq => ?_
    by_cases hzg : z = g
    · have he_mem : e ∈ (↑(insert e (F.erase g)) : Set E) := by simp
      have hsub_ins : (F.erase g : Set E) ⊆ (↑(insert e (F.erase g)) : Set E) := by
        intro r hr; exact mem_insert_of_mem hr
      have hab' : Joins ends (↑(insert e (F.erase g)) : Set E) a b :=
        (hu.mono hsub_ins).trans ((Joins.of_mem he_mem hee).trans (hvb.symm.mono hsub_ins))
      rw [hzg, hge, Sym2.eq_iff] at hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab'
      · exact hab'.symm
    · exact Joins.of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzg, hzF⟩)) hpq

/-- `msfForType E t` is indeed a maximum spanning forest of `G^t_{eq}(E)`. -/
theorem isMaxSpanningForestForType_msfForType {m n : ℕ} (E : Finset (TypedEquation m n))
    (t : Fin 4) : IsMaxSpanningForestForType E (msfForType E t) t := by
  refine ⟨isSpanningForest_msfForType E t, ?_⟩
  set M := msfForType E t
  have hM : IsSpanningForest typedEnds (typeSlice E t) M := isSpanningForest_msfForType E t
  suffices ∀ k F, IsSpanningForest typedEnds (typeSlice E t) F → (F \ M).card = k →
      ∑ e ∈ F, e.len ≤ ∑ e ∈ M, e.len from
    fun F hF => this (F \ M).card F hF rfl
  intro k
  induction k with
  | zero =>
    intro F hF hcard
    have hFM : F ⊆ M := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcard)
    have hMF : M ⊆ F := by
      intro e heM
      by_contra heF
      let a : Fin m × Fin n := (⟨e.r₁, e.r₁_bound.lt_bound e.len_pos⟩,
        ⟨e.c₁, e.c₁_bound.lt_bound e.len_pos⟩)
      let b : Fin m × Fin n := (⟨e.r₂, e.r₂_bound.lt_bound e.len_pos⟩,
        ⟨e.c₂, e.c₂_bound.lt_bound e.len_pos⟩)
      have hab : typedEnds e = s(a, b) := typedEnds_eq e
      have hjoinF : Joins typedEnds (F : Set (TypedEquation m n)) a b :=
        hF.joins e (hM.subset heM) a b hab
      have hsub : (F : Set (TypedEquation m n)) ⊆ (M : Set (TypedEquation m n)) \ {e} := by
        intro x hxF
        exact ⟨hFM hxF, fun hxe => heF (hxe ▸ hxF)⟩
      exact isAcyclic_iff.mp hM.isAcyclic e heM a b hab (hjoinF.mono hsub)
    rw [Subset.antisymm hFM hMF]
  | succ k ih =>
    intro F hF hcard
    have hne : (F \ M).Nonempty := card_pos.mp (by omega)
    obtain ⟨g, hg⟩ := hne
    have hgF : g ∈ F := (mem_sdiff.mp hg).1
    have hgM : g ∉ M := (mem_sdiff.mp hg).2
    have hgS : g ∈ typeSlice E t := hF.subset hgF
    let a : Fin m × Fin n := (⟨g.r₁, g.r₁_bound.lt_bound g.len_pos⟩,
      ⟨g.c₁, g.c₁_bound.lt_bound g.len_pos⟩)
    let b : Fin m × Fin n := (⟨g.r₂, g.r₂_bound.lt_bound g.len_pos⟩,
      ⟨g.c₂, g.c₂_bound.lt_bound g.len_pos⟩)
    have hab : typedEnds g = s(a, b) := typedEnds_eq g
    have hnot_ab : ¬ Joins typedEnds (F.erase g : Set (TypedEquation m n)) a b := by
      have hfg : (F.erase g : Set (TypedEquation m n)) = (F : Set (TypedEquation m n)) \ {g} := by
        ext x; simp
      rw [hfg]
      exact isAcyclic_iff.mp hF.isAcyclic g hgF a b hab
    have hjoinM : Joins typedEnds {f | f ∈ M ∧ maxKey f ≤ maxKey g} a b :=
      joins_msf_of_mem (ends := typedEnds) (w := maxKey) hgS hab
    let Q : Set (Fin m × Fin n) := {z | Joins typedEnds (F.erase g : Set (TypedEquation m n)) a z}
    obtain ⟨e, heM_le, hcut⟩ :=
      hjoinM.exists_mem_edgeCut (P := Q) (Joins.refl a) hnot_ab
    have heM : e ∈ M := heM_le.1
    have hlen : g.len ≤ e.len := le_len_of_maxKey_le heM_le.2
    rw [mem_edgeCut_iff] at hcut
    rcases hcut with ⟨u, v, huv, huQ, hvQ⟩
    have hF' : IsSpanningForest typedEnds (typeSlice E t) (insert e (F.erase g)) :=
      joins_cut_swap_isSpanningForest hF hgF hab (hM.subset heM) huv huQ hvQ
    have he_not_Fg : e ∉ F.erase g := by
      intro heFg
      exact hvQ (huQ.trans (Joins.of_mem heFg huv))
    have hsdiff : insert e (F.erase g) \ M = (F \ M).erase g := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxg, hxF⟩, hxM⟩
        · exact absurd heM hxM
        · exact ⟨hxg, hxF, hxM⟩
      · rintro ⟨hxg, hxF, hxM⟩
        exact ⟨Or.inr ⟨hxg, hxF⟩, hxM⟩
    have hcard' : (insert e (F.erase g) \ M).card = k := by
      rw [hsdiff, card_erase_of_mem hg, hcard]
      omega
    have hih := ih (insert e (F.erase g)) hF' hcard'
    have hsum_F : ∑ x ∈ F, x.len = g.len + ∑ x ∈ F.erase g, x.len :=
      (add_sum_erase F (fun x => x.len) hgF).symm
    have hsum_F' : ∑ x ∈ insert e (F.erase g), x.len = e.len + ∑ x ∈ F.erase g, x.len :=
      sum_insert he_not_Fg
    omega

/-- Cycle/bottleneck property of any maximum spanning forest `F` of `G^t_{eq}(E)`: every
type-`t` equation `e ∈ typeSlice E t` has its endpoints joined in `F` using only equations
of side length at least `e.len` (`main.tex:522-525`). -/
theorem joins_ge_len_of_isMaxSpanningForestForType {m n : ℕ}
    {E F : Finset (TypedEquation m n)} {t : Fin 4}
    (hF : IsMaxSpanningForestForType E F t) {e : TypedEquation m n} (he : e ∈ typeSlice E t)
    {a b : Fin m × Fin n} (hab : typedEnds e = s(a, b)) :
    Joins typedEnds {f | f ∈ F ∧ e.len ≤ f.len} a b := by
  by_cases heF : e ∈ F
  · exact Joins.of_mem ⟨heF, le_rfl⟩ hab
  · by_cases hEq : a = b
    · subst hEq; exact Joins.refl a
    · have hjoin : Joins typedEnds (F : Set (TypedEquation m n)) a b :=
        hF.1.joins e he a b hab
      obtain ⟨g, hgF, hge, hnlt⟩ := exists_bottleneck (w := maxKey) hEq hjoin
      have hset : {x | x ∈ F ∧ maxKey x ≤ maxKey g} =
          insert g {x | x ∈ F ∧ maxKey x < maxKey g} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨hxF, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr ⟨hxF, hlt⟩
          · exact Or.inl (maxKey_injective heq)
        · rintro (rfl | ⟨hxF, hlt⟩)
          · exact ⟨hgF, le_rfl⟩
          · exact ⟨hxF, le_of_lt hlt⟩
      rw [hset, joins_insert_iff] at hge
      rcases hge with hlt | ⟨x, y, hxy, hax, hyb⟩
      · exact absurd hlt hnlt
      · have hsub_lt : {z | z ∈ F ∧ maxKey z < maxKey g} ⊆ (F.erase g : Set _) := by
          intro z ⟨hzF, hzlt⟩
          exact mem_erase.mpr ⟨fun hzg => ne_of_lt hzlt (congrArg maxKey hzg), hzF⟩
        have hax' : Joins typedEnds (F.erase g : Set _) a x := hax.mono hsub_lt
        have hyb' : Joins typedEnds (F.erase g : Set _) y b := hyb.mono hsub_lt
        have hnot_ab : ¬ Joins typedEnds (F.erase g : Set _) a b := by
          intro hjab
          have hxy_j : Joins typedEnds (F.erase g : Set _) x y :=
            hax'.symm.trans (hjab.trans hyb'.symm)
          have hfg : (F.erase g : Set (TypedEquation m n)) = (F : Set _) \ {g} := by
            ext z; simp
          rw [hfg] at hxy_j
          exact isAcyclic_iff.mp hF.1.isAcyclic g hgF x y hxy hxy_j
        have hnot_xb : ¬ Joins typedEnds (F.erase g : Set _) x b := by
          intro hxb
          exact hnot_ab (hax'.trans hxb)
        have hF' : IsSpanningForest typedEnds (typeSlice E t) (insert e (F.erase g)) :=
          joins_cut_swap_isSpanningForest hF.1 hgF hxy he hab hax'.symm hnot_xb
        have he_not_Fg : e ∉ F.erase g := fun h => heF (mem_of_mem_erase h)
        have hmax := hF.2 (insert e (F.erase g)) hF'
        have hsum_F : ∑ w ∈ F, w.len = g.len + ∑ w ∈ F.erase g, w.len :=
          (add_sum_erase F (fun w => w.len) hgF).symm
        have hsum_F' : ∑ w ∈ insert e (F.erase g), w.len = e.len + ∑ w ∈ F.erase g, w.len :=
          sum_insert he_not_Fg
        have heg : e.len ≤ g.len := by omega
        have hsub_ge : insert g {z | z ∈ F ∧ maxKey z < maxKey g} ⊆
            {f | f ∈ F ∧ e.len ≤ f.len} := by
          intro z hz
          rcases hz with rfl | ⟨hzF, hzlt⟩
          · exact ⟨hgF, heg⟩
          · exact ⟨hzF, heg.trans (le_len_of_maxKey_le (le_of_lt hzlt))⟩
        have hjoin_ins : Joins typedEnds (insert g {z | z ∈ F ∧ maxKey z < maxKey g}) a b := by
          rw [joins_insert_iff]
          exact Or.inr ⟨x, y, hxy, hax, hyb⟩
        exact hjoin_ins.mono hsub_ge

/-! ## Lemma 6 (`lemma:MSF`, `main.tex:516-525`) -/

private theorem typedPosGraph_reachable_of_joins_same_type {m n : ℕ}
    {F : Finset (TypedEquation m n)} {t : Fin 4}
    (ht : ∀ f ∈ F, f.corner = t)
    {u v : ℕ} {a b : Fin m × Fin n}
    (hjoin : Joins typedEnds {f | f ∈ F ∧ u < f.len ∧ v < f.len} a b)
    (ha₁ : InBounds1D (cornerRowBottom t) a.1.val (u + 1) m)
    (ha₂ : InBounds1D (cornerColRight t) a.2.val (v + 1) n)
    (hb₁ : InBounds1D (cornerRowBottom t) b.1.val (u + 1) m)
    (hb₂ : InBounds1D (cornerColRight t) b.2.val (v + 1) n) :
    (typedPosGraph F).Reachable
      (⟨shiftBy (cornerRowBottom t) a.1.val u, ha₁.shiftBy_lt (Nat.lt_succ_self u)⟩,
       ⟨shiftBy (cornerColRight t) a.2.val v, ha₂.shiftBy_lt (Nat.lt_succ_self v)⟩)
      (⟨shiftBy (cornerRowBottom t) b.1.val u, hb₁.shiftBy_lt (Nat.lt_succ_self u)⟩,
       ⟨shiftBy (cornerColRight t) b.2.val v, hb₂.shiftBy_lt (Nat.lt_succ_self v)⟩) := by
  let S : Set (TypedEquation m n) := {f | f ∈ F ∧ u < f.len ∧ v < f.len}
  let shift (p : Fin m × Fin n) : Option (Fin m × Fin n) :=
    if h : InBounds1D (cornerRowBottom t) p.1.val (u + 1) m ∧
           InBounds1D (cornerColRight t) p.2.val (v + 1) n then
      some (⟨shiftBy (cornerRowBottom t) p.1.val u, h.1.shiftBy_lt (Nat.lt_succ_self u)⟩,
            ⟨shiftBy (cornerColRight t) p.2.val v, h.2.shiftBy_lt (Nat.lt_succ_self v)⟩)
    else none
  let R (x y : Option (Fin m × Fin n)) : Prop :=
    match x, y with
    | some p, some q => (typedPosGraph F).Reachable p q
    | none, none => True
    | _, _ => False
  have hR_trans : ∀ x y z, R x y → R y z → R x z := by
    rintro (_ | p) (_ | q) (_ | r) h1 h2
    · trivial
    · exact False.elim h2
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h2
    · exact h1.trans h2
  have hR_refl : ∀ x, R x x := by
    rintro (_ | p)
    · trivial
    · exact SimpleGraph.Reachable.refl p
  have hstep : ∀ f ∈ S, ∀ x y, typedEnds f = s(x, y) → R (shift x) (shift y) := by
    intro f ⟨hfF, hu, hv⟩ x y hxy
    have hft : f.corner = t := ht f hfF
    have h1b : InBounds1D (cornerRowBottom t) f.r₁ (u + 1) m ∧
        InBounds1D (cornerColRight t) f.c₁ (v + 1) n := by
      have hr := f.r₁_bound; have hc := f.c₁_bound; rw [hft] at hr hc
      exact ⟨hr.mono_len (Nat.succ_le_of_lt hu), hc.mono_len (Nat.succ_le_of_lt hv)⟩
    have h2b : InBounds1D (cornerRowBottom t) f.r₂ (u + 1) m ∧
        InBounds1D (cornerColRight t) f.c₂ (v + 1) n := by
      have hr := f.r₂_bound; have hc := f.c₂_bound; rw [hft] at hr hc
      exact ⟨hr.mono_len (Nat.succ_le_of_lt hu), hc.mono_len (Nat.succ_le_of_lt hv)⟩
    have hreach12 : (typedPosGraph F).Reachable (f.cell₁ u v hu hv) (f.cell₂ u v hu hv) := by
      by_cases heq : f.cell₁ u v hu hv = f.cell₂ u v hu hv
      · rw [heq]
      · refine SimpleGraph.Adj.reachable ?_
        rw [typedPosGraph_eq, posGraph_adj_iff]
        refine ⟨heq, f.toEquation, mem_image_of_mem _ hfF, ?_⟩
        rw [TypedEquation.toEquation_pairs_iff]
        exact ⟨u, v, hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    rw [typedEnds_eq, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change R (if h : _ then _ else none) (if h : _ then _ else none)
      rw [dite_eq_left_of_eq_true (eq_true h1b), dite_eq_left_of_eq_true (eq_true h2b)]
      change (typedPosGraph F).Reachable _ _
      have heq1 : (⟨shiftBy (cornerRowBottom t) f.r₁ u, h1b.1.shiftBy_lt (Nat.lt_succ_self u)⟩,
          ⟨shiftBy (cornerColRight t) f.c₁ v, h1b.2.shiftBy_lt (Nat.lt_succ_self v)⟩) =
          f.cell₁ u v hu hv := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [hft]
      have heq2 : (⟨shiftBy (cornerRowBottom t) f.r₂ u, h2b.1.shiftBy_lt (Nat.lt_succ_self u)⟩,
          ⟨shiftBy (cornerColRight t) f.c₂ v, h2b.2.shiftBy_lt (Nat.lt_succ_self v)⟩) =
          f.cell₂ u v hu hv := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [hft]
      rw [heq1, heq2]
      exact hreach12
    · change R (if h : _ then _ else none) (if h : _ then _ else none)
      rw [dite_eq_left_of_eq_true (eq_true h2b), dite_eq_left_of_eq_true (eq_true h1b)]
      change (typedPosGraph F).Reachable _ _
      have heq1 : (⟨shiftBy (cornerRowBottom t) f.r₁ u, h1b.1.shiftBy_lt (Nat.lt_succ_self u)⟩,
          ⟨shiftBy (cornerColRight t) f.c₁ v, h1b.2.shiftBy_lt (Nat.lt_succ_self v)⟩) =
          f.cell₁ u v hu hv := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [hft]
      have heq2 : (⟨shiftBy (cornerRowBottom t) f.r₂ u, h2b.1.shiftBy_lt (Nat.lt_succ_self u)⟩,
          ⟨shiftBy (cornerColRight t) f.c₂ v, h2b.2.shiftBy_lt (Nat.lt_succ_self v)⟩) =
          f.cell₂ u v hu hv := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [hft]
      rw [heq1, heq2]
      exact hreach12.symm
  have hmain : ∀ x y, Joins typedEnds S x y → R (shift x) (shift y) := by
    intro x y hxy
    rw [joins_iff_reachable] at hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact hR_refl _
    | @cons p q r hadj _ ih =>
      rw [toSimpleGraph_adj] at hadj
      rcases hadj with ⟨_, ⟨f, hfS⟩, hpq⟩
      exact hR_trans _ _ _ (hstep f hfS p q hpq) ih
  have hres := hmain a b hjoin
  have ha : InBounds1D (cornerRowBottom t) a.1.val (u + 1) m ∧
      InBounds1D (cornerColRight t) a.2.val (v + 1) n := ⟨ha₁, ha₂⟩
  have hb : InBounds1D (cornerRowBottom t) b.1.val (u + 1) m ∧
      InBounds1D (cornerColRight t) b.2.val (v + 1) n := ⟨hb₁, hb₂⟩
  dsimp only [shift] at hres
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)] at hres
  exact hres

/-- **Lemma 6 (`lemma:MSF`, `main.tex:516-525`)**: for every typed equation system `E` and any
choice of maximum spanning forests `F t` of the type-`t` subgraphs `G^t_{eq}(E)` (`t = 0,1,2,3`),
their union `⋃ t, F t` is equivalent to `E`. -/
theorem lemma_MSF {m n : ℕ} (E : Finset (TypedEquation m n))
    (F : Fin 4 → Finset (TypedEquation m n))
    (hF : ∀ t : Fin 4, IsMaxSpanningForestForType E (F t) t) :
    TypedEquiv (Finset.univ.biUnion F) E := by
  have hsub_all : Finset.univ.biUnion F ⊆ E := by
    intro f hf
    rcases mem_biUnion.mp hf with ⟨t, _, hft⟩
    exact typeSlice_subset E t ((hF t).1.subset hft)
  rw [typedEquiv_iff, equiv_iff]
  intro p q
  constructor
  · exact SimpleGraph.Reachable.mono (posGraph_mono (image_subset_image hsub_all))
  · refine posGraph_reachable_of_forall_pairs fun eq heq x y hxy => ?_
    rcases mem_image.mp heq with ⟨e, heE, rfl⟩
    rw [TypedEquation.toEquation_pairs_iff] at hxy
    rcases hxy with ⟨u, v, hu, hv, hdir⟩
    set t := e.corner
    have he_slice : e ∈ typeSlice E t := mem_typeSlice.mpr ⟨heE, rfl⟩
    have hjoin := joins_ge_len_of_isMaxSpanningForestForType (hF t) he_slice (typedEnds_eq e)
    have hsub_len : {f | f ∈ F t ∧ e.len ≤ f.len} ⊆ {f | f ∈ F t ∧ u < f.len ∧ v < f.len} := by
      intro f hf
      exact ⟨hf.1, Nat.lt_of_lt_of_le hu hf.2, Nat.lt_of_lt_of_le hv hf.2⟩
    have hjoin' : Joins typedEnds {f | f ∈ F t ∧ u < f.len ∧ v < f.len}
        (⟨e.r₁, e.r₁_bound.lt_bound e.len_pos⟩, ⟨e.c₁, e.c₁_bound.lt_bound e.len_pos⟩)
        (⟨e.r₂, e.r₂_bound.lt_bound e.len_pos⟩, ⟨e.c₂, e.c₂_bound.lt_bound e.len_pos⟩) :=
      hjoin.mono hsub_len
    have ht_all : ∀ f ∈ F t, f.corner = t := fun f hf =>
      (mem_typeSlice.mp ((hF t).1.subset hf)).2
    have h1r : InBounds1D (cornerRowBottom t) e.r₁ (u + 1) m :=
      e.r₁_bound.mono_len (Nat.succ_le_of_lt hu)
    have h1c : InBounds1D (cornerColRight t) e.c₁ (v + 1) n :=
      e.c₁_bound.mono_len (Nat.succ_le_of_lt hv)
    have h2r : InBounds1D (cornerRowBottom t) e.r₂ (u + 1) m :=
      e.r₂_bound.mono_len (Nat.succ_le_of_lt hu)
    have h2c : InBounds1D (cornerColRight t) e.c₂ (v + 1) n :=
      e.c₂_bound.mono_len (Nat.succ_le_of_lt hv)
    have hreach_raw := typedPosGraph_reachable_of_joins_same_type ht_all hjoin' h1r h1c h2r h2c
    have hcell1 : (⟨shiftBy (cornerRowBottom t) e.r₁ u, h1r.shiftBy_lt (Nat.lt_succ_self u)⟩,
        ⟨shiftBy (cornerColRight t) e.c₁ v, h1c.shiftBy_lt (Nat.lt_succ_self v)⟩) =
        e.cell₁ u v hu hv := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [t]
    have hcell2 : (⟨shiftBy (cornerRowBottom t) e.r₂ u, h2r.shiftBy_lt (Nat.lt_succ_self u)⟩,
        ⟨shiftBy (cornerColRight t) e.c₂ v, h2c.shiftBy_lt (Nat.lt_succ_self v)⟩) =
        e.cell₂ u v hu hv := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [t]
    rw [hcell1, hcell2, typedPosGraph_eq] at hreach_raw
    have hsub_t : F t ⊆ Finset.univ.biUnion F := subset_biUnion_of_mem F (mem_univ t)
    have hreach_U : (posGraph ((Finset.univ.biUnion F).image TypedEquation.toEquation)).Reachable
        (e.cell₁ u v hu hv) (e.cell₂ u v hu hv) :=
      hreach_raw.mono (posGraph_mono (image_subset_image hsub_t))
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hreach_U
    · exact hreach_U.symm

/-! ## Lemma 2 (`lemma:reduce`, `main.tex:321-330`): `Reduce(E)` -/

/-- The `Reduce(E)` operator: `⋃_{t=0}^3 MSF(G^t_{eq}(E))` (`main.tex:321-328`). -/
noncomputable def reduce {m n : ℕ} (E : Finset (TypedEquation m n)) :
    Finset (TypedEquation m n) :=
  Finset.univ.biUnion (msfForType E)

/-- `reduce E ⊆ E`. -/
theorem reduce_subset {m n : ℕ} (E : Finset (TypedEquation m n)) : reduce E ⊆ E := by
  intro e he
  rcases mem_biUnion.mp he with ⟨t, _, ht⟩
  exact typeSlice_subset E t (msfForType_subset_typeSlice E t ht)

/-- `reduce E` is type-acyclic (`main.tex:323`). -/
theorem reduce_isTypeAcyclic {m n : ℕ} (E : Finset (TypedEquation m n)) :
    IsTypeAcyclic (reduce E) := by
  rw [isTypeAcyclic_iff]
  intro t
  have hslice : typeSlice (reduce E) t = msfForType E t := by
    ext e
    simp only [mem_typeSlice, reduce, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, hes⟩, hcor⟩
      have hsc : e.corner = s := (mem_typeSlice.mp (msfForType_subset_typeSlice E s hes)).2
      rw [← hcor, hsc]
      exact hes
    · intro het
      exact ⟨⟨t, het⟩, (mem_typeSlice.mp (msfForType_subset_typeSlice E t het)).2⟩
  rw [hslice]
  exact isAcyclic_msfForType E t

/-- `reduce E ≡ E` (`main.tex:323`). -/
theorem reduce_equiv {m n : ℕ} (E : Finset (TypedEquation m n)) :
    TypedEquiv (reduce E) E :=
  lemma_MSF E (msfForType E) (isMaxSpanningForestForType_msfForType E)

/-- `reduce` preserves `k`-specialness. -/
theorem reduce_isKSpecial {m n k : ℕ} {E : Finset (TypedEquation m n)}
    (h : SysIsKSpecial k E) : SysIsKSpecial k (reduce E) :=
  sysIsKSpecial_iff.mpr fun e he => (sysIsKSpecial_iff.mp h) e (reduce_subset E he)

/-- `reduce` preserves `k`-shortness. -/
theorem reduce_isKShort {m n k : ℕ} {E : Finset (TypedEquation m n)}
    (h : SysIsKShort k E) : SysIsKShort k (reduce E) :=
  sysIsKShort_iff.mpr fun e he => (sysIsKShort_iff.mp h) e (reduce_subset E he)

/-- Total edge count across the four type-`t` multigraphs passed to `MSF` equals `|E|`. -/
theorem sum_card_typeSlice {m n : ℕ} (E : Finset (TypedEquation m n)) :
    ∑ t : Fin 4, (typeSlice E t).card = E.card := by
  have hunion : E = Finset.univ.biUnion (typeSlice E) := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_typeSlice]
    exact ⟨fun he => ⟨e.corner, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
  conv_rhs => rw [hunion]
  rw [card_biUnion]
  intro t₁ _ t₂ _ hne
  change Disjoint (typeSlice E t₁) (typeSlice E t₂)
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact hne ((mem_typeSlice.mp he1).2.symm.trans (mem_typeSlice.mp he2).2)

/-- **Lemma 2 (`lemma:reduce`, `main.tex:321-325`)**: `reduce E` is a type-acyclic subset of
`E` equivalent to `E`, its four type-subgraph MSF inputs total `|E|` edges, and if `E` is
`k`-special (with `m, n ≥ 1`), then `|reduce E| ≤ 4 (15/16)^{2k} m n` (in fact `<`). -/
theorem lemma_reduce {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Finset (TypedEquation m n)} (hspec : SysIsKSpecial k E) :
    reduce E ⊆ E ∧
    IsTypeAcyclic (reduce E) ∧
    TypedEquiv (reduce E) E ∧
    ∑ t : Fin 4, (typeSlice E t).card = E.card ∧
    ((reduce E).card : ℝ) ≤ 4 * (15 / 16 : ℝ) ^ (2 * k) * (m * n) :=
  ⟨reduce_subset E, reduce_isTypeAcyclic E, reduce_equiv E, sum_card_typeSlice E,
    le_of_lt (card_lt_of_isKSpecial_of_isTypeAcyclic hm hn (reduce_isKSpecial hspec)
      (reduce_isTypeAcyclic E))⟩

end Papers.arxiv_2608_13408
