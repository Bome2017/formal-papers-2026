module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Tactic.FinCases

/-!
# Edge-Ideal Monomial Powers and Matching Helpers (`arXiv:2604.23428`)

Establishes the monomial-power characterization of edge ideals, the dominating closed-neighborhood
property of monomial colon witnesses `(G.edgeIdeal k ^ t).colon {monomial α 1} = idealOfVars`,
the matching equivalence for projected monomials `weightOf π S`, and general `maxMatchedOn` /
bipartite Gallai–Edmonds helper lemmas used by `Papers.arxiv_2604_23428.EdgeIdealGallaiEdmonds`
(*Associated primes of powers of closed neighborhood ideals and diameters of graphs*,
`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu). Every ingredient is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `edgeIdeal_isSquarefreeMonomialIdeal`
- `single_pair_mem_edgeIdeal`
- `monomial_mem_edgeIdeal_pow_iff`
- `edgeIdeal_colon_setClosedNeighborSet_eq_univ`
- `weightOf`
- `monomial_weightOf_mem_edgeIdeal_pow_iff`
- `maxMatchedOn_partition`, `maxMatchedOn_le_erase_add_two`, `maxMatchedOn_map_embedding_le`
- `bipartite_gallaiEdmondsComps_card_eq_one`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2 (monomial-power and
  matching-equivalence preliminaries for Theorem 2.7).
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Monomial Powers of Edge Ideals and Dominating Colon Support -/

private lemma finsupp_sum_apply' {V ι : Type*} (f : ι → V →₀ ℕ) (S : Finset ι) (u : V) :
    (∑ x ∈ S, f x) u = ∑ x ∈ S, f x u := map_sum (Finsupp.applyAddHom u) f S

private lemma X_mul_monomial_eq {V k : Type*} [CommSemiring k] (u : V) (α : V →₀ ℕ) :
    MvPolynomial.X u * MvPolynomial.monomial α (1 : k) =
      MvPolynomial.monomial (Finsupp.single u 1 + α) (1 : k) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma pos_of_notMem_pow {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} {t : ℕ}
    (hx : x ∉ I ^ t) : 1 ≤ t :=
  Nat.pos_of_ne_zero fun h ↦ hx (by simp [h, Ideal.one_eq_top])

private lemma single_pair_le {V : Type*} {u v : V} (hne : u ≠ v) {δ : V →₀ ℕ}
    (hu : 1 ≤ δ u) (hv : 1 ≤ δ v) : Finsupp.single u 1 + Finsupp.single v 1 ≤ δ := fun w ↦ by
  classical
  by_cases hwu : u = w <;> by_cases hwv : v = w
  exacts [absurd (hwu.trans hwv.symm) hne, by subst hwu; simpa [hwv] using hu,
    by subst hwv; simpa [hwu] using hv, by simp [hwu, hwv]]

private lemma single_pair_sum_le {V ι : Type*} {e : ι → V × V} {j : ι} {S : Finset ι}
    (hj : j ∈ S) {α : V →₀ ℕ}
    (hle : ∑ i ∈ S, (Finsupp.single (e i).1 1 + Finsupp.single (e i).2 1) ≤ α) :
    Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1 ≤ α :=
  (Finset.single_le_sum (f := fun i ↦ Finsupp.single (e i).1 1 + Finsupp.single (e i).2 1)
    (fun _ _ ↦ zero_le) hj).trans hle

/-- The edge ideal `G.edgeIdeal R` of any simple graph `G` is a squarefree monomial ideal. -/
theorem edgeIdeal_isSquarefreeMonomialIdeal {V R : Type*} [CommSemiring R]
    (G : SimpleGraph V) : MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) :=
  G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R ▸
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- If `u` and `v` are adjacent in `G`, the quadratic monomial `X u * X v` lies in
`G.edgeIdeal k`. -/
theorem single_pair_mem_edgeIdeal {V k : Type*} [Field k] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) :
    MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : k) ∈ G.edgeIdeal k := by
  simpa only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] using
    G.mul_X_mem_edgeIdeal_of_adj k h

/-- A monomial `monomial δ 1` belongs to `G.edgeIdeal k ^ m` if and only if `δ` dominates
the degree vector of a family of `m` edges of `G`. -/
theorem monomial_mem_edgeIdeal_pow_iff {V k : Type*} [Field k] {G : SimpleGraph V}
    {m : ℕ} {δ : V →₀ ℕ} :
    MvPolynomial.monomial δ (1 : k) ∈ G.edgeIdeal k ^ m ↔
      ∃ e : Fin m → V × V, (∀ j, G.Adj (e j).1 (e j).2) ∧
        (∑ j : Fin m, (Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1)) ≤ δ := by
  classical
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    (edgeIdeal_isSquarefreeMonomialIdeal (R := k) G).isMonomialIdeal.mem_monomialUpperSet_pow_iff]
  refine ⟨fun ⟨f, hf, hfle⟩ ↦ ?_, fun ⟨e, hadj, hle⟩ ↦ ⟨fun j ↦
    Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1,
    fun j ↦ MvPolynomial.mem_monomialUpperSet_iff.mpr (single_pair_mem_edgeIdeal (hadj j)), hle⟩⟩
  have hex : ∀ j : Fin m, ∃ p : V × V,
      G.Adj p.1 p.2 ∧ Finsupp.single p.1 1 + Finsupp.single p.2 1 ≤ f j := fun j ↦ by
    have hni := (G.mem_edgeIdeal_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mp (hf j)))
      (f j) (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hni; push Not at hni
    obtain ⟨u, hu, v, hv, hne, hadj⟩ := hni
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hu hv
    exact ⟨(u, v), hadj,
      single_pair_le hne (Nat.one_le_iff_ne_zero.mpr hu) (Nat.one_le_iff_ne_zero.mpr hv)⟩
  choose e hadj hle using hex; exact ⟨e, hadj, (Finset.sum_le_sum fun j _ ↦ hle j).trans hfle⟩

/-- If `monomial α 1 ∉ G.edgeIdeal k ^ t` and `X v * monomial α 1 ∈ G.edgeIdeal k ^ t` for
every vertex `v`, then the closed neighborhood of `α.support` is `Set.univ`. -/
theorem edgeIdeal_colon_setClosedNeighborSet_eq_univ {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t) :
    G.setClosedNeighborSet (α.support : Set V) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun v ↦ (G.mem_setClosedNeighborSet _ v).mpr ?_
  by_cases hv : v ∈ α.support; · exact Or.inl hv
  obtain ⟨e, hadj, hle⟩ :=
    monomial_mem_edgeIdeal_pow_iff.mp (X_mul_monomial_eq (k := k) v α ▸ hcolon v)
  obtain ⟨j, hj⟩ : ∃ j : Fin t, (e j).1 = v ∨ (e j).2 = v := by
    by_contra! hall; refine hnot (monomial_mem_edgeIdeal_pow_iff.mpr ⟨e, hadj, fun w ↦ ?_⟩)
    by_cases hwv : w = v
    · subst hwv; rw [finsupp_sum_apply', Finset.sum_eq_zero fun j _ ↦ by
        simp [Finsupp.single_eq_of_ne (Ne.symm (hall j).1),
          Finsupp.single_eq_of_ne (Ne.symm (hall j).2)]]; exact Nat.zero_le _
    · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hwv] using hle w
  have hterm := single_pair_sum_le (Finset.mem_univ j) hle
  have go : ∀ {a b : V}, G.Adj a b → a = v → Finsupp.single a 1 + Finsupp.single b 1 ≤
      Finsupp.single v 1 + α → ∃ u ∈ (α.support : Set V), G.Adj u v := fun {a b} hab ha h ↦ by
    subst ha; have hb := h b
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hab.ne.symm] at hb
    exact ⟨b, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)), hab.symm⟩
  exact Or.inr (hj.elim (fun h1 ↦ go (hadj j) h1 hterm)
    (fun h2 ↦ go (hadj j).symm h2 (by rw [add_comm]; exact hterm)))

/-! ### 2. Matching Equivalence and Gallai–Edmonds Helper Lemmas -/

/-- Degree vector `∑ x ∈ S, Finsupp.single (π x) 1` induced by `π : W₀ → V` on `S`. -/
@[expose] noncomputable def weightOf {V W₀ : Type*} (π : W₀ → V) (S : Finset W₀) : V →₀ ℕ :=
  ∑ x ∈ S, Finsupp.single (π x) 1

/-- Definitional unfolding of `weightOf`. -/
theorem weightOf_def {V W₀ : Type*} (π : W₀ → V) (S : Finset W₀) :
    weightOf π S = ∑ x ∈ S, Finsupp.single (π x) 1 := rfl

private lemma weightOf_erase_pair {V W₀ : Type*} [DecidableEq W₀] (π : W₀ → V)
    {S : Finset W₀} {x y : W₀} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    weightOf π S =
      Finsupp.single (π x) 1 + Finsupp.single (π y) 1 + weightOf π ((S.erase x).erase y) := by
  rw [weightOf, ← Finset.add_sum_erase S _ hx,
    ← Finset.add_sum_erase (S.erase x) _ (Finset.mem_erase.mpr ⟨hne.symm, hy⟩), ← add_assoc]; rfl

private lemma one_le_weightOf_iff {V W₀ : Type*} (π : W₀ → V) (S : Finset W₀) (u : V) :
    1 ≤ weightOf π S u ↔ ∃ x ∈ S, π x = u := by
  classical
  simp only [weightOf, finsupp_sum_apply', Nat.one_le_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff,
    not_forall, Finsupp.single_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by split_ifs at h with h' <;> simp_all⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by simp [h]⟩⟩

private lemma isMatchOn_restrict {W₀ : Type*} [DecidableEq W₀] {H : SimpleGraph W₀}
    {S T : Finset W₀} {m : W₀ → Option W₀} (hm : H.IsMatchOn S m)
    (hclosed : ∀ a ∈ T, ∀ b, m a = some b → b ∈ T) :
    H.IsMatchOn T (fun z ↦ if z ∈ T then m z else none) := by
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
    (by_cases ha : a ∈ T; swap; · simp [ha] at hab) <;> simp only [ha, ↓reduceIte] at hab
  · exact ⟨ha, hclosed a ha b hab, (hm.1 a b hab).2.2⟩
  · simp only [hclosed a ha b hab, ↓reduceIte, hm.2 a b hab]

private lemma matchedOn_restrict {W₀ : Type*} [DecidableEq W₀] (T : Finset W₀)
    (m : W₀ → Option W₀) : SimpleGraph.matchedOn T (fun z ↦ if z ∈ T then m z else none) =
      (T.filter fun z ↦ (m z).isSome).card := by
  rw [SimpleGraph.matchedOn_def]; congr 1; ext z; simp +contextual

private lemma isMatchOn_insert_pair {W₀ : Type*} [DecidableEq W₀] {H : SimpleGraph W₀}
    {S S' : Finset W₀} {mat' : W₀ → Option W₀} (hm' : H.IsMatchOn S' mat')
    {x y : W₀} (hxS : x ∈ S) (hyS : y ∈ S) (hx' : x ∉ S') (hy' : y ∉ S')
    (hsub : S' ⊆ S) (hadj : H.Adj x y) :
    let mat : W₀ → Option W₀ := fun z ↦ if z = x then some y else if z = y then some x else mat' z
    H.IsMatchOn S mat ∧ SimpleGraph.matchedOn S mat = SimpleGraph.matchedOn S' mat' + 2 := by
  intro mat; have hne := H.ne_of_adj hadj; have hm_S := SimpleGraph.isMatchOn_mono hm' hsub
  have hmx' := SimpleGraph.isMatchOn_none_of_notMem hm' hx'
  have hmy' := SimpleGraph.isMatchOn_none_of_notMem hm' hy'
  refine ⟨⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, ?_⟩
  · simp only [mat] at hab; split_ifs at hab with h1 h2
    exacts [by cases hab; exact ⟨h1 ▸ hxS, hyS, h1 ▸ hadj⟩,
      by cases hab; exact ⟨h2 ▸ hyS, hxS, h2 ▸ hadj.symm⟩, hm_S.1 a b hab]
  · simp only [mat] at hab ⊢; split_ifs at hab with h1 h2
    · cases hab; simp [hne.symm, h1]
    · cases hab; simp [h2]
    · have hby : b ≠ y := fun h ↦ by have := hm_S.2 a b hab; rw [h, hmy'] at this; cases this
      have hbx : b ≠ x := fun h ↦ by have := hm_S.2 a b hab; rw [h, hmx'] at this; cases this
      simp [hbx, hby, hm_S.2 a b hab]
  · have hfilt : S.filter (fun z ↦ (mat z).isSome) =
        insert x (insert y (S'.filter fun z ↦ (mat' z).isSome)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, mat]
      by_cases hzx : z = x; · subst hzx; simp [hxS]
      by_cases hzy : z = y; · subst hzy; simp [hyS, hne.symm]
      simp only [hzx, ↓reduceIte, hzy, false_or]
      refine ⟨fun ⟨_, hm⟩ ↦ let ⟨w, hw⟩ := Option.isSome_iff_exists.mp hm
        ⟨(hm'.1 z w hw).1, by simp [hw]⟩, fun ⟨hzS', hmz'⟩ ↦ ⟨hsub hzS', hmz'⟩⟩
    rw [SimpleGraph.matchedOn_def, hfilt, Finset.card_insert_of_notMem (by simp [hne, hx']),
      Finset.card_insert_of_notMem (by simp [hy']), SimpleGraph.matchedOn_def]

/-- A monomial `monomial (weightOf π S) 1` belongs to `G.edgeIdeal k ^ m` if and only if
`G.comap π` admits a matching on `S` of size `2 * m`. -/
theorem monomial_weightOf_mem_edgeIdeal_pow_iff {V W₀ k : Type*} [Field k]
    {G : SimpleGraph V} (π : W₀ → V) (S : Finset W₀) (m : ℕ) :
    MvPolynomial.monomial (weightOf π S) (1 : k) ∈ G.edgeIdeal k ^ m ↔
      ∃ mat, (G.comap π).IsMatchOn S mat ∧ SimpleGraph.matchedOn S mat = 2 * m := by
  classical
  induction m generalizing S with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, mul_zero, true_iff]
            exact ⟨fun _ ↦ none, (G.comap π).isMatchOn_none S, SimpleGraph.matchedOn_none S⟩
  | succ m ih =>
    constructor
    · intro hmem; obtain ⟨e, hadj, hle⟩ := monomial_mem_edgeIdeal_pow_iff.mp hmem
      have h0 := single_pair_sum_le (Finset.mem_univ (0 : Fin (m + 1))) hle
      have pick : ∀ u, 1 ≤ (Finsupp.single (e 0).1 (1 : ℕ) +
          Finsupp.single (e 0).2 1 : V →₀ ℕ) u → ∃ z ∈ S, π z = u :=
        fun _ hu ↦ (one_le_weightOf_iff π S _).mp (hu.trans (h0 _))
      obtain ⟨x, hxS, hxu⟩ := pick (e 0).1 (by simp)
      obtain ⟨y, hyS, hyv⟩ := pick (e 0).2 (by simp)
      have hadj_xy : (G.comap π).Adj x y := show G.Adj (π x) (π y) by rw [hxu, hyv]; exact hadj 0
      let S' := (S.erase x).erase y
      have hle' : (∑ j : Fin m, (Finsupp.single (e j.succ).1 (1 : ℕ) +
          Finsupp.single (e j.succ).2 1)) ≤ weightOf π S' := by
        have hs := hle; rw [Fin.sum_univ_succ, ← hxu, ← hyv,
          weightOf_erase_pair π hxS hyS ((G.comap π).ne_of_adj hadj_xy)] at hs
        exact le_of_add_le_add_left hs
      obtain ⟨mat', hmat', _⟩ :=
        (ih S').mp (monomial_mem_edgeIdeal_pow_iff.mpr ⟨_, fun j ↦ hadj j.succ, hle'⟩)
      obtain ⟨hmat, _⟩ := isMatchOn_insert_pair hmat' hxS hyS (by simp [S']) (by simp [S'])
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hadj_xy
      exact ⟨_, hmat, by omega⟩
    · rintro ⟨mat, hmat, _⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < SimpleGraph.matchedOn S mat by omega)
      obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
      have hxS := (Finset.mem_filter.mp hx).1; have hyS := (hmat.1 x y hxy).2.1
      have hadj := (hmat.1 x y hxy).2.2; have hne := (G.comap π).ne_of_adj hadj
      have hyx := hmat.2 x y hxy; let S' := (S.erase x).erase y
      have hcl : ∀ a ∈ S', ∀ b, mat a = some b → b ∈ S' := fun a ha b hab ↦
        Finset.mem_erase.mpr ⟨fun hb ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            (Option.some.inj ((hmat.2 a b hab).symm.trans (hb ▸ hyx))),
          Finset.mem_erase.mpr ⟨fun hb ↦ (Finset.mem_erase.mp ha).1
            (Option.some.inj ((hmat.2 a b hab).symm.trans (hb ▸ hxy))), (hmat.1 a b hab).2.1⟩⟩
      let mat' : W₀ → Option W₀ := fun z ↦ if z ∈ S' then mat z else none
      have hfilt : S.filter (fun z ↦ (mat z).isSome) =
          insert x (insert y (S'.filter fun z ↦ (mat z).isSome)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hzx : z = x; · subst hzx; simp [hxS, hxy]
        by_cases hzy : z = y; · subst hzy; simp [hyS, hyx, hne.symm]
        simp [S', hzx, hzy]
      have hcard_eq : SimpleGraph.matchedOn S mat = SimpleGraph.matchedOn S' mat' + 2 := by
        rw [SimpleGraph.matchedOn_def, hfilt, matchedOn_restrict,
          Finset.card_insert_of_notMem (by simp [hne, S']),
          Finset.card_insert_of_notMem (by simp [S'])]
      have hmem' := (ih S').mpr ⟨mat', isMatchOn_restrict hmat hcl, by omega⟩
      rw [weightOf_erase_pair π hxS hyS hne, pow_succ', ← mul_one (1 : k),
        ← MvPolynomial.monomial_mul_monomial]
      exact Ideal.mul_mem_mul (single_pair_mem_edgeIdeal hadj) hmem'

/-- Maximum matching size on `S` decomposes additively over a partition `P` of `S` with no
edges between distinct parts. -/
theorem maxMatchedOn_partition {W₀ ι : Type*} [DecidableEq W₀]
    (H : SimpleGraph W₀) (S : Finset W₀) (I : Finset ι) (P : ι → Finset W₀)
    (hdisj : (I : Set ι).PairwiseDisjoint P) (hun : I.biUnion P = S)
    (hnocross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ H.Adj x y) :
    H.maxMatchedOn S = ∑ i ∈ I, H.maxMatchedOn (P i) := by
  classical
  have hPsub : ∀ i ∈ I, P i ⊆ S := fun i hi x hx ↦ hun ▸ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have hle : H.maxMatchedOn S ≤ ∑ i ∈ I, H.maxMatchedOn (P i) := by
    obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
    have hcl : ∀ i ∈ I, ∀ a ∈ P i, ∀ b, m a = some b → b ∈ P i := fun i hi a ha b hab ↦ by
      obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp (hun ▸ (hm.1 a b hab).2.1)
      exact (by_contra fun hne ↦ hnocross i hi j hj hne a ha b hbj (hm.1 a b hab).2.2 : i = j) ▸
        hbj
    rw [← hmax, SimpleGraph.matchedOn_def, ← hun, Finset.filter_biUnion, Finset.card_biUnion
      (fun i hi j hj hij ↦ Finset.disjoint_filter_filter (hdisj hi hj hij))]
    exact Finset.sum_le_sum fun i hi ↦ (matchedOn_restrict (P i) m).symm ▸
      SimpleGraph.matchedOn_le_maxMatchedOn (isMatchOn_restrict hm (hcl i hi))
  have hge : ∑ i ∈ I, H.maxMatchedOn (P i) ≤ H.maxMatchedOn S := by
    choose mi hmi hmaxi using fun i : ι ↦ H.exists_isMatchOn_maxMatchedOn (P i)
    let m : W₀ → Option W₀ := fun x ↦ if h : ∃ i, i ∈ I ∧ x ∈ P i then mi h.choose x else none
    have hm_eq : ∀ {i x}, i ∈ I → x ∈ P i → m x = mi i x := fun {i x} hi hx ↦ by
      have hex : ∃ j, j ∈ I ∧ x ∈ P j := ⟨i, hi, hx⟩
      dsimp [m]; rw [dite_eq_left hex, show hex.choose = i from by_contra fun hne ↦
        Finset.disjoint_left.mp (hdisj hex.choose_spec.1 hi hne) hex.choose_spec.2 hx]
    have hm : H.IsMatchOn S m := by
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
        (by_cases ha : ∃ i, i ∈ I ∧ a ∈ P i; swap; · simp [m, ha] at hab) <;>
        obtain ⟨i, hi, hai⟩ := ha <;> rw [hm_eq hi hai] at hab
      · exact ⟨hPsub i hi hai, hPsub i hi ((hmi i).1 a b hab).2.1, ((hmi i).1 a b hab).2.2⟩
      · rw [hm_eq hi ((hmi i).1 a b hab).2.1]; exact (hmi i).2 a b hab
    have hsum : SimpleGraph.matchedOn S m = ∑ i ∈ I, H.maxMatchedOn (P i) := by
      rw [SimpleGraph.matchedOn_def, ← hun, Finset.filter_biUnion, Finset.card_biUnion
        (fun i hi j hj hij ↦ Finset.disjoint_filter_filter (hdisj hi hj hij))]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [← hmaxi i, SimpleGraph.matchedOn_def]; congr 1; ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun hx ↦ by rw [hm_eq hi hx]
    exact hsum ▸ SimpleGraph.matchedOn_le_maxMatchedOn hm
  exact le_antisymm hle hge

/-- Deleting a single vertex `v₀` reduces `H.maxMatchedOn S` by at most `2`. -/
theorem maxMatchedOn_le_erase_add_two {W₀ : Type*} [DecidableEq W₀]
    (H : SimpleGraph W₀) (S : Finset W₀) (v₀ : W₀) :
    H.maxMatchedOn S ≤ H.maxMatchedOn (S.erase v₀) + 2 := by
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
  let T : Finset W₀ := S.filter fun z ↦ z ≠ v₀ ∧ m z ≠ some v₀
  have hTsub : T ⊆ S.erase v₀ := fun _ hz ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, (Finset.mem_filter.mp hz).1⟩
  have hcl : ∀ a ∈ T, ∀ b, m a = some b → b ∈ T := fun a ha b hab ↦
    Finset.mem_filter.mpr ⟨(hm.1 a b hab).2.1, fun h ↦ (Finset.mem_filter.mp ha).2.2 (h ▸ hab),
      fun h ↦ (Finset.mem_filter.mp ha).2.1 (Option.some.inj ((hm.2 a b hab).symm.trans h))⟩
  let extra : Finset W₀ := match m v₀ with | none => {v₀} | some b => {v₀, b}
  have hsub : S.filter (fun x ↦ (m x).isSome) ⊆ (T.filter fun x ↦ (m x).isSome) ∪ extra :=
    fun x hx ↦ by
      obtain ⟨hxS, hmx⟩ := Finset.mem_filter.mp hx
      by_cases hxv : x = v₀; · subst hxv; cases hmv : m x <;> simp [extra, hmv]
      by_cases hmxv : m x = some v₀; · simp [extra, hm.2 x v₀ hmxv]
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, hxv, hmxv⟩, hmx⟩)
  have hex : extra.card ≤ 2 := by
    cases hmv : m v₀ <;> simp only [extra, hmv]; exacts [by simp, Finset.card_le_two]
  rw [← hmax, SimpleGraph.matchedOn_def]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [← matchedOn_restrict T m,
    SimpleGraph.matchedOn_eq_of_isMatchOn (isMatchOn_restrict hm hcl) hTsub]
  exact Nat.add_le_add (SimpleGraph.matchedOn_le_maxMatchedOn
    (SimpleGraph.isMatchOn_mono (isMatchOn_restrict hm hcl) hTsub)) hex

/-- A graph embedding `f : H₁ ↪g H₂` pulls back matchings, so
`H₂.maxMatchedOn (S.map f.toEmbedding) ≤ H₁.maxMatchedOn S`. -/
theorem maxMatchedOn_map_embedding_le {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : H₁ ↪g H₂) (S : Finset W₁) :
    H₂.maxMatchedOn (S.map f.toEmbedding) ≤ H₁.maxMatchedOn S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  have : Nonempty W₁ := ⟨x₀⟩; let g : W₂ → W₁ := Function.invFun f
  have hgf : ∀ x : W₁, g (f x) = x := Function.leftInverse_invFun f.injective
  obtain ⟨m₂, hm₂, hmax₂⟩ := H₂.exists_isMatchOn_maxMatchedOn (S.map f.toEmbedding)
  let m₁ : W₁ → Option W₁ := fun x ↦ (m₂ (f x)).map g
  have hm₁ : H₁.IsMatchOn S m₁ := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun x₁ x₂ hx ↦ ?_⟩ <;>
      (simp only [m₁, Option.map_eq_some_iff] at hx ⊢; obtain ⟨y₂, hy₂, hgy⟩ := hx)
    · obtain ⟨x₁', hx₁', hfx₁'⟩ := Finset.mem_map.mp (hm₂.1 (f x₁) y₂ hy₂).1
      obtain ⟨x₂', hx₂', rfl⟩ := Finset.mem_map.mp (hm₂.1 (f x₁) y₂ hy₂).2.1
      simp only [RelEmbedding.coe_toEmbedding, hgf] at hgy; subst hgy
      obtain rfl : x₁' = x₁ := f.injective hfx₁'
      exact ⟨hx₁', hx₂', f.map_rel_iff.mp (hm₂.1 (f x₁') (f x₂') hy₂).2.2⟩
    · obtain ⟨x₂', _, rfl⟩ := Finset.mem_map.mp (hm₂.1 (f x₁) y₂ hy₂).2.1
      simp only [RelEmbedding.coe_toEmbedding, hgf] at hgy; subst hgy
      exact ⟨f x₁, hm₂.2 (f x₁) (f x₂') hy₂, hgf x₁⟩
  have hcard : SimpleGraph.matchedOn S m₁ = SimpleGraph.matchedOn (S.map f.toEmbedding) m₂ := by
    rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
    refine Finset.card_bij (fun x _ ↦ f x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1,
        rfl⟩, by simpa [m₁] using (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ f.injective h) fun y hy ↦ ?_
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, by simpa [m₁] using (Finset.mem_filter.mp hy).2⟩, rfl⟩
  exact (hmax₂.symm.trans hcard.symm) ▸ SimpleGraph.matchedOn_le_maxMatchedOn hm₁

/-- In a bipartite induced subgraph `B[S]`, every Gallai–Edmonds odd component `K` has
cardinality `1`. -/
theorem bipartite_gallaiEdmondsComps_card_eq_one {W₀ : Type*}
    {B : SimpleGraph W₀} {S K : Finset W₀}
    (hB : (B.induce (S : Set W₀)).IsBipartite) (hK : K ∈ B.gallaiEdmondsComps S) :
    K.card = 1 := by
  classical
  obtain ⟨hKne, hKD, hKconn⟩ := (B.gallaiEdmondsComps_props S).1 K hK
  by_contra hne1; have hKge2 : 2 ≤ K.card := by have := Finset.card_pos.mpr hKne; omega
  obtain ⟨cS⟩ := hB
  let c : (B.induce (K : Set W₀)).Coloring (Fin 2) :=
    cS.comp ⟨fun x ↦ ⟨x.1, B.gallaiEdmondsD_subset S (hKD x.2)⟩, fun h ↦ h⟩
  let c' : W₀ → Fin 2 := fun x ↦ if hx : x ∈ K then c ⟨x, hx⟩ else 0
  have hc'_mem : ∀ {x} (hx : x ∈ K), c' x = c ⟨x, hx⟩ := fun hx ↦ dite_eq_left hx
  let part (k₀ : Fin 2) : Finset W₀ := K.filter fun x ↦ c' x = k₀
  have hstep : ∀ k₀ : Fin 2, ∀ u ∈ part k₀, ∀ v ∈ K, B.Adj u v → v ∈ part (1 - k₀) :=
    fun k₀ u hu v hv huv ↦ by
      have hcol := c.valid (show (B.induce (K : Set W₀)).Adj ⟨u, (Finset.mem_filter.mp hu).1⟩
        ⟨v, hv⟩ from huv)
      rw [← hc'_mem (Finset.mem_filter.mp hu).1, ← hc'_mem hv] at hcol
      have := (Finset.mem_filter.mp hu).2; refine Finset.mem_filter.mpr ⟨hv, ?_⟩
      fin_cases k₀ <;> rcases (by omega : c' v = 0 ∨ c' v = 1) with h | h <;> omega
  have hdiff : ∀ k₀ : Fin 2, (part k₀).Nonempty →
      (part k₀).card = (part (1 - k₀)).card + 1 := fun k₀ ⟨x₀, hx₀A⟩ ↦ by
    have hx₀K : x₀ ∈ K := (Finset.mem_filter.mp hx₀A).1
    obtain ⟨_, m, hm, hmax, hmx₀⟩ := SimpleGraph.mem_gallaiEdmondsD.mp (hKD hx₀K)
    have htight := (B.gallai_edmonds_tightness hm hmax).2 K hK
    have huniq : ∀ z ∈ K, z ≠ x₀ → ∃ w ∈ K, m z = some w := fun z hzK hzx ↦ by
      by_contra! hno; refine hzx (htight.unique ⟨hzK, ?_⟩ ⟨hx₀K, Or.inl hmx₀⟩)
      cases hmz : m z with
      | none => exact Or.inl rfl | some y => exact Or.inr ⟨y, rfl, fun hyK ↦ hno y hyK hmz⟩
    have hk_inv : 1 - (1 - k₀) = k₀ := by fin_cases k₀ <;> rfl
    have hbij : ((part k₀).erase x₀).card = (part (1 - k₀)).card := by
      refine Finset.card_bij (fun z _ ↦ (m z).getD z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
        fun w hwB ↦ ?_
      · obtain ⟨hzx, hzA⟩ := Finset.mem_erase.mp hz
        obtain ⟨w, hwK, hzw⟩ := huniq z (Finset.mem_filter.mp hzA).1 hzx
        simpa [hzw] using hstep k₀ z hzA w hwK (hm.1 z w hzw).2.2
      · obtain ⟨w₁, _, hw₁⟩ := huniq z₁ (Finset.mem_filter.mp (Finset.mem_erase.mp hz₁).2).1
          (Finset.mem_erase.mp hz₁).1
        obtain ⟨w₂, _, hw₂⟩ := huniq z₂ (Finset.mem_filter.mp (Finset.mem_erase.mp hz₂).2).1
          (Finset.mem_erase.mp hz₂).1
        simp only [hw₁, hw₂, Option.getD_some] at h; subst h
        exact Option.some.inj ((hm.2 z₁ w₁ hw₁).symm.trans (hm.2 z₂ w₁ hw₂))
      · obtain ⟨z, hzK, hwz⟩ := huniq w (Finset.mem_filter.mp hwB).1 fun h ↦ by
          have := (Finset.mem_filter.mp hx₀A).2; have := (Finset.mem_filter.mp hwB).2
          subst h; fin_cases k₀ <;> omega
        have hzw := hm.2 w z hwz; have hzx : z ≠ x₀ := fun h ↦ by rw [h, hmx₀] at hzw; cases hzw
        exact ⟨z, Finset.mem_erase.mpr
          ⟨hzx, hk_inv ▸ hstep (1 - k₀) w hwB z hzK (hm.1 w z hwz).2.2⟩, by simp [hzw]⟩
    have := Finset.card_erase_add_one hx₀A; omega
  obtain ⟨x₀, hx₀⟩ := hKne; obtain ⟨y₀, hy₀, hyx⟩ := Finset.exists_mem_ne hKge2 x₀
  obtain ⟨w⟩ := hKconn ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
  obtain ⟨z, hadj, _, _⟩ :=
    Walk.exists_eq_cons_of_ne (fun h ↦ hyx (congrArg Subtype.val h).symm) w
  have hc : c' x₀ ≠ c' z.1 := by simpa [← hc'_mem hx₀, ← hc'_mem z.2] using c.valid hadj
  have h1 := hdiff (c' x₀) ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have h2 := hdiff (1 - c' x₀) ⟨z.1, Finset.mem_filter.mpr ⟨z.2, by
    rcases (by omega : c' x₀ = 0 ∨ c' x₀ = 1) with h₀ | h₀ <;>
      rcases (by omega : c' z.1 = 0 ∨ c' z.1 = 1) with h₁ | h₁ <;> simp_all⟩⟩
  have hk : 1 - (1 - c' x₀) = c' x₀ := by
    rcases (by omega : c' x₀ = 0 ∨ c' x₀ = 1) with h | h <;> simp [h]
  rw [hk] at h2; omega

end Papers.arxiv_2604_23428

end
