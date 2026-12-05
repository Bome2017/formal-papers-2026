module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.Ideal.Maps
public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.GraphMetrics
public import Papers.arxiv_2601_10845.DomainConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Product Connectivity and Subgraph Girth for $n$-Total Graphs

Formalization of the product-ring connectivity and subgraph-girth theorems in Section 2.1 of
M. AbiHabib and A. Badawi, *The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`):
coordinate-pullback connectivity transfer on finite products of commutative rings, repaired
first-coordinate product connectivity and its two-ideal coprimality equivalence, distinct-coordinate
product connectivity with extended diameter `2`, and extended girth classifications for
`n-TG(D)` and `n-TG(R \ D)`.

## Main declarations

* `Papers.arxiv_2601_10845.nTotalGraph_pi_coord_connected_iff`: coordinate-pullback connectivity
  transfer between `Π i, R i` and a single factor `R i₀`.
* `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_connected_iff_of_odd`,
  `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_connected_iff_of_pow_eq_neg_one`: connectivity of
  `nTotalGraph (Π i, R i)` over pullbacks of ideals from the first factor, characterized by finite
  spanning of `⊤` in `R ⟨0, hk⟩`.
* `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_odd`: two-ideal
  specialization reducing connectivity to `IsCoprime P₀ P₁`.
* `Papers.arxiv_2601_10845.nTotalGraph_pi_connected_and_ediam_eq_two_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.nTotalGraph_pi_connected_and_ediam_eq_two_of_odd`: connectivity and
  extended diameter `2` when two prime ideals come from distinct coordinate projections.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_idealUnion_egirth_mem`: extended girth of
  `n-TG(D)` lies in `{3, ⊤}`.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_egirth_mem`: extended girth of
  `n-TG(R \ D)` over pairwise incomparable prime ideals of an integral domain lies in
  `{3, 4, ⊤}` across all characteristics and all exponents `n` (covering both parts (2) and (3)
  of Theorem 2.38 unconditionally).
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section ProductCoordinateConnectivity

private lemma walk_pi_coord_reachable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (i₀ : ι) {D₀ : Set (R i₀)} {n : ℕ} {x y : Π i, R i}
    (w : (nTotalGraph (Π i, R i) {z : Π i, R i | z i₀ ∈ D₀} n).Walk x y) :
    (nTotalGraph (R i₀) D₀ n).Reachable (x i₀) (y i₀) := by
  induction w with
  | nil => exact Reachable.rfl
  | @cons a c b hadj _ ih =>
    rw [nTotalGraph_adj] at hadj
    by_cases hac : a i₀ = c i₀
    · exact hac ▸ ih
    · have hadj₀ : (nTotalGraph (R i₀) D₀ n).Adj (a i₀) (c i₀) :=
        (nTotalGraph_adj (R i₀) D₀ n).mpr ⟨hac, hadj.2⟩
      exact hadj₀.reachable.trans ih

private lemma walk_lift_pi_coord {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (i₀ : ι) {D₀ : Set (R i₀)} {n : ℕ} {a b : R i₀}
    (w : (nTotalGraph (R i₀) D₀ n).Walk a b) :
    ∀ (x y : Π i, R i), x i₀ = a → y i₀ = b → a ≠ b →
      (nTotalGraph (Π i, R i) {z : Π i, R i | z i₀ ∈ D₀} n).Reachable x y := by
  classical
  induction w with
  | nil =>
    intro _ _ _ _ hab
    exact absurd rfl hab
  | @cons a c b hadj _ ih =>
    intro x y hxa hyb _
    rw [nTotalGraph_adj] at hadj
    by_cases hcb : c = b
    · subst hcb
      have hxy : x ≠ y := fun h ↦ hadj.1 (hxa.symm.trans ((congrFun h i₀).trans hyb))
      have hmem : (x ^ n + y ^ n) i₀ ∈ D₀ := by
        simpa only [Pi.add_apply, Pi.pow_apply, hxa, hyb] using hadj.2
      exact Adj.reachable ((nTotalGraph_adj _ _ n).mpr ⟨hxy, hmem⟩)
    · let z : Π i, R i := Function.update 0 i₀ c
      have hzi : z i₀ = c := Function.update_self i₀ c 0
      have hxz : x ≠ z := fun h ↦ hadj.1 (hxa.symm.trans ((congrFun h i₀).trans hzi))
      have hmem : (x ^ n + z ^ n) i₀ ∈ D₀ := by
        simpa only [Pi.add_apply, Pi.pow_apply, hxa, hzi] using hadj.2
      have hadj_xz : (nTotalGraph (Π i, R i) {u : Π i, R i | u i₀ ∈ D₀} n).Adj x z :=
        (nTotalGraph_adj _ _ n).mpr ⟨hxz, hmem⟩
      exact hadj_xz.reachable.trans (ih z y hzi hyb hcb)

/-- For an indexed product of commutative rings and a subset `D₀` of the `i₀`-th factor
containing `0`, when `1 ≤ n`, the `n`-total graph on `Π i, R i` with respect to
`{x | x i₀ ∈ D₀}` is connected iff the `n`-total graph on `R i₀` with respect to `D₀` is
connected. -/
theorem nTotalGraph_pi_coord_connected_iff {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (i₀ : ι) {D₀ : Set (R i₀)} (h0 : (0 : R i₀) ∈ D₀) {n : ℕ} (hn : 1 ≤ n) :
    (nTotalGraph (Π i, R i) {x : Π i, R i | x i₀ ∈ D₀} n).Connected ↔
      (nTotalGraph (R i₀) D₀ n).Connected := by
  classical
  let D : Set (Π i, R i) := {x : Π i, R i | x i₀ ∈ D₀}
  constructor
  · intro hconn
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
    let x : Π i, R i := Function.update 0 i₀ a
    let y : Π i, R i := Function.update 0 i₀ b
    obtain ⟨w⟩ := hconn x y
    simpa only [x, y, Function.update_self] using walk_pi_coord_reachable i₀ w
  · intro hconn₀
    have hreach0 : ∀ v : Π i, R i, (nTotalGraph (Π i, R i) D n).Reachable 0 v := by
      intro v
      by_cases hv : v = 0
      · subst hv; exact Reachable.rfl
      · by_cases hv0 : v i₀ = 0
        · refine Adj.reachable ((nTotalGraph_adj _ D n).mpr ⟨Ne.symm hv, ?_⟩)
          change ((0 : Π i, R i) ^ n + v ^ n) i₀ ∈ D₀
          simp [hv0, zero_pow (by omega : n ≠ 0), h0]
        · obtain ⟨w⟩ := hconn₀ 0 (v i₀)
          exact walk_lift_pi_coord i₀ w 0 v rfl rfl (Ne.symm hv0)
    rw [connected_iff]
    exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y), ⟨0⟩⟩

private lemma pi_comap_iUnion_eq {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (i₀ : ι) {α : Type*} (P : α → Ideal (R i₀)) :
    (⋃ j, (Ideal.comap (Pi.evalRingHom R i₀) (P j) : Set (Π i, R i))) =
      {x : Π i, R i | x i₀ ∈ ⋃ j, (P j : Set (R i₀))} := by
  ext x
  simp

/-- When `1 ≤ k`, `1 ≤ ℓ`, and `n` is odd, `n-TG(Π i, R i)` over the union of first-coordinate
pullbacks of ideals `P : Fin ℓ → Ideal (R ⟨0, hk⟩)` is connected iff finitely many elements of
`⋃ j, P j` generate the unit ideal in `R ⟨0, hk⟩`. -/
theorem nTotalGraph_pi_fst_connected_iff_of_odd {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : Fin ℓ → Ideal (R ⟨0, hk⟩))
    {n : ℕ} (hn : Odd n) :
    (nTotalGraph (Π i, R i)
      (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, hk⟩) (P j) : Set (Π i, R i))) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R ⟨0, hk⟩,
        (∀ r, x r ∈ ⋃ j, (P j : Set (R ⟨0, hk⟩))) ∧ Ideal.span (Set.range x) = ⊤ := by
  have hn1 : 1 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  have h0 : (0 : R ⟨0, hk⟩) ∈ ⋃ j, (P j : Set (R ⟨0, hk⟩)) :=
    Set.mem_iUnion.mpr ⟨⟨0, hℓ⟩, (P ⟨0, hℓ⟩).zero_mem⟩
  rw [pi_comap_iUnion_eq R ⟨0, hk⟩ P, nTotalGraph_pi_coord_connected_iff R ⟨0, hk⟩ h0 hn1,
    connected_iff_exists_span_eq_top_of_odd P hn]

/-- When `1 ≤ k`, `1 ≤ ℓ`, `1 ≤ n`, and `-1` is an `n`-th power in `R ⟨0, hk⟩`,
`n-TG(Π i, R i)` over the union of first-coordinate pullbacks of `P : Fin ℓ → Ideal (R ⟨0, hk⟩)`
is connected iff finitely many elements of `⋃ j, P j` generate the unit ideal in `R ⟨0, hk⟩`. -/
theorem nTotalGraph_pi_fst_connected_iff_of_pow_eq_neg_one {k : ℕ} (hk : 1 ≤ k)
    (R : Fin k → Type*) [∀ i, CommRing (R i)] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (P : Fin ℓ → Ideal (R ⟨0, hk⟩)) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : R ⟨0, hk⟩, u ^ n = -1) :
    (nTotalGraph (Π i, R i)
      (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, hk⟩) (P j) : Set (Π i, R i))) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R ⟨0, hk⟩,
        (∀ r, x r ∈ ⋃ j, (P j : Set (R ⟨0, hk⟩))) ∧ Ideal.span (Set.range x) = ⊤ := by
  have h0 : (0 : R ⟨0, hk⟩) ∈ ⋃ j, (P j : Set (R ⟨0, hk⟩)) :=
    Set.mem_iUnion.mpr ⟨⟨0, hℓ⟩, (P ⟨0, hℓ⟩).zero_mem⟩
  rw [pi_comap_iUnion_eq R ⟨0, hk⟩ P, nTotalGraph_pi_coord_connected_iff R ⟨0, hk⟩ h0 hn,
    connected_iff_exists_span_eq_top_of_pow_eq_neg_one P hn hu]

private lemma exists_sum_one_two_ideals_iff_isCoprime {S : Type*} [CommRing S] (P₀ P₁ : Ideal S) :
    (∃ m : ℕ, ∃ x : Fin m → S,
      (∀ i, x i ∈ ⋃ j : Fin 2, ((if j = 0 then P₀ else P₁ : Ideal S) : Set S)) ∧ ∑ i, x i = 1) ↔
      IsCoprime P₀ P₁ := by
  constructor
  · rintro ⟨m, x, hx, hsum⟩
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, ← hsum]
    refine Submodule.sum_mem (P₀ ⊔ P₁) fun r _ ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx r)
    by_cases hj0 : j = 0
    · subst hj0
      exact Ideal.mem_sup_left (by simpa using hj)
    · exact Ideal.mem_sup_right (by simpa [hj0] using hj)
  · intro hcop
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
    refine ⟨2, fun i ↦ if i = 0 then a else b, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        exact Set.mem_iUnion.mpr ⟨0, by simpa using ha⟩
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        simpa [hi] using hb
    · rw [Fin.sum_univ_two]
      simpa using hab

private lemma pi_two_ideals_set_eq {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] (P₀ P₁ : Ideal (R ⟨0, hk⟩)) :
    ({x : Π i, R i | x ⟨0, hk⟩ ∈ P₀} ∪ {x : Π i, R i | x ⟨0, hk⟩ ∈ P₁}) =
      {x : Π i, R i | x ⟨0, hk⟩ ∈
        ⋃ j : Fin 2, ((if j = 0 then P₀ else P₁ : Ideal (R ⟨0, hk⟩)) : Set (R ⟨0, hk⟩))} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro (h0 | h1)
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by simpa using h1⟩
  · rintro ⟨j, hj⟩
    by_cases hj0 : j = 0
    · left; simpa [hj0] using hj
    · right; simpa [hj0] using hj

/-- When `1 ≤ k`, `1 ≤ n`, and `-1` is an `n`-th power in `R ⟨0, hk⟩`, `n-TG(Π i, R i)` over
the pullback of two ideals `P₀, P₁` of `R ⟨0, hk⟩` is connected iff `IsCoprime P₀ P₁`. -/
theorem nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_pow_eq_neg_one {k : ℕ}
    (hk : 1 ≤ k) (R : Fin k → Type*) [∀ i, CommRing (R i)]
    (P₀ P₁ : Ideal (R ⟨0, hk⟩)) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : R ⟨0, hk⟩, u ^ n = -1) :
    (nTotalGraph (Π i, R i)
      ({x : Π i, R i | x ⟨0, hk⟩ ∈ P₀} ∪ {x : Π i, R i | x ⟨0, hk⟩ ∈ P₁}) n).Connected ↔
      IsCoprime P₀ P₁ := by
  have h0 : (0 : R ⟨0, hk⟩) ∈
      ⋃ j : Fin 2, ((if j = 0 then P₀ else P₁ : Ideal (R ⟨0, hk⟩)) : Set (R ⟨0, hk⟩)) :=
    Set.mem_iUnion.mpr ⟨0, P₀.zero_mem⟩
  rw [pi_two_ideals_set_eq hk R P₀ P₁, nTotalGraph_pi_coord_connected_iff R ⟨0, hk⟩ h0 hn,
    connected_iff_sum_one_of_pow_eq_neg_one
      (fun j : Fin 2 ↦ if j = 0 then P₀ else P₁) hn hu,
    exists_sum_one_two_ideals_iff_isCoprime]

/-- When `1 ≤ k` and `n` is odd, `n-TG(Π i, R i)` over the pullback of two ideals `P₀, P₁` of
`R ⟨0, hk⟩` is connected iff `IsCoprime P₀ P₁`. -/
theorem nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_odd {k : ℕ} (hk : 1 ≤ k)
    (R : Fin k → Type*) [∀ i, CommRing (R i)] (P₀ P₁ : Ideal (R ⟨0, hk⟩))
    {n : ℕ} (hn : Odd n) :
    (nTotalGraph (Π i, R i)
      ({x : Π i, R i | x ⟨0, hk⟩ ∈ P₀} ∪ {x : Π i, R i | x ⟨0, hk⟩ ∈ P₁}) n).Connected ↔
      IsCoprime P₀ P₁ :=
  have hn1 : 1 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_pow_eq_neg_one
    hk R P₀ P₁ hn1 ⟨-1, hn.neg_one_pow⟩

/-- If a union `D` of prime ideals in a product of commutative rings contains two pullbacks of
ideals along distinct coordinates `i ≠ j`, `1 ≤ n`, and `-1` is an `n`-th power in
`Π s, R s`, then `n-TG(Π s, R s)` is connected with extended diameter `2`. -/
theorem nTotalGraph_pi_connected_and_ediam_eq_two_of_pow_eq_neg_one {κ : Type*}
    (R : κ → Type*) [∀ i, CommRing (R i)] {ι : Type*} (Q : ι → Ideal (Π i, R i))
    (hQ : ∀ a, (Q a).IsPrime)
    (hcoord : ∃ (a b : ι) (i j : κ) (P₁ : Ideal (R i)) (P₂ : Ideal (R j)),
      i ≠ j ∧ Q a = Ideal.comap (Pi.evalRingHom R i) P₁ ∧
        Q b = Ideal.comap (Pi.evalRingHom R j) P₂)
    {n : ℕ} (hn : 1 ≤ n) (hu : ∃ u : Π i, R i, u ^ n = -1) :
    (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).Connected ∧
      (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).ediam = 2 := by
  classical
  obtain ⟨a, b, i, j, P₁, P₂, hij, hQa, hQb⟩ := hcoord
  let e : Π s, R s := Function.update 0 j 1
  have heQa : e ∈ Q a := by
    rw [hQa, Ideal.mem_comap]
    change Function.update (0 : Π s, R s) j 1 i ∈ P₁
    rw [Function.update_of_ne hij]
    exact P₁.zero_mem
  have h1eQb : 1 - e ∈ Q b := by
    rw [hQb, Ideal.mem_comap]
    change (1 - e) j ∈ P₂
    simp [e, P₂.zero_mem]
  have hcop : IsCoprime (Q a) (Q b) :=
    Ideal.isCoprime_iff_exists.mpr ⟨e, heQa, 1 - e, h1eQb, add_sub_cancel e 1⟩
  have hab : a ≠ b := fun h ↦ by
    subst h
    have h1 : (1 : Π s, R s) ∈ Q a := by
      simpa only [add_sub_cancel] using (Q a).add_mem heQa h1eQb
    exact (hQ a).ne_top ((Q a).eq_top_iff_one.mpr h1)
  exact nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one
    Q hQ hn hu ⟨a, b, hab, hcop⟩

/-- If a union `D` of prime ideals in a product of commutative rings contains two pullbacks of
ideals along distinct coordinates `i ≠ j` and `n` is odd, then `n-TG(Π s, R s)` is connected with
extended diameter `2`. -/
theorem nTotalGraph_pi_connected_and_ediam_eq_two_of_odd {κ : Type*} (R : κ → Type*)
    [∀ i, CommRing (R i)] {ι : Type*} (Q : ι → Ideal (Π i, R i)) (hQ : ∀ a, (Q a).IsPrime)
    (hcoord : ∃ (a b : ι) (i j : κ) (P₁ : Ideal (R i)) (P₂ : Ideal (R j)),
      i ≠ j ∧ Q a = Ideal.comap (Pi.evalRingHom R i) P₁ ∧
        Q b = Ideal.comap (Pi.evalRingHom R j) P₂)
    {n : ℕ} (hn : Odd n) :
    (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).Connected ∧
      (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).ediam = 2 :=
  have hn1 : 1 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  nTotalGraph_pi_connected_and_ediam_eq_two_of_pow_eq_neg_one
    R Q hQ hcoord hn1 ⟨-1, hn.neg_one_pow⟩

end ProductCoordinateConnectivity

section SubgraphGirth

/-- For any nonempty union `D` of ideals in a commutative ring `R` and `1 ≤ n`, the induced
subgraph `n-TG(D)` has extended girth `3` or `⊤`. -/
theorem nTotalGraph_induce_idealUnion_egirth_mem {R ι : Type*} [CommRing R] [Nonempty ι]
    (P : ι → Ideal R) {n : ℕ} (hn : 1 ≤ n) :
    ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))).egirth ∈
      ({3, ⊤} : Set ℕ∞) := by
  let D : Set R := ⋃ i, (P i : Set R)
  let H := (nTotalGraph R D n).induce D
  have h0 : (0 : R) ∈ D := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (P _).zero_mem⟩
  let v₀ : D := ⟨0, h0⟩
  have hadj_zero : ∀ u : D, u ≠ v₀ → H.Adj v₀ u := by
    intro u hu
    rw [nTotalGraph_induce_adj]
    refine ⟨fun h ↦ hu (Subtype.ext h.symm), ?_⟩
    rw [zero_pow (by omega : n ≠ 0), zero_add]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp u.2
    exact Set.mem_iUnion.mpr ⟨i, Ideal.pow_mem_of_mem (P i) hi n hn⟩
  by_cases htri : ∃ u v : D, u ≠ v₀ ∧ v ≠ v₀ ∧ H.Adj u v
  · obtain ⟨u, v, hu0, hv0, huv⟩ := htri
    have hc := isCycle_of_three (hadj_zero u hu0) huv (hadj_zero v hv0).symm
    have hle : H.egirth ≤ 3 := by simpa using hc.egirth_le_length
    have hge : 3 ≤ H.egirth := H.three_le_egirth
    exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm hle hge))
  · push Not at htri
    have hedge_zero : ∀ {u v : D}, H.Adj u v → u = v₀ ∨ v = v₀ := by
      intro u v huv
      by_contra! hne
      exact htri u v hne.1 hne.2 huv
    refine Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (egirth_eq_top.mpr ?_)))
    intro a w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    have h01 : H.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
    have h12 : H.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
    have h23 : H.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
    have hinj02 : w.getVert 0 ≠ w.getVert 2 :=
      hw.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega)
    have hinj13 : w.getVert 1 ≠ w.getVert 3 :=
      hw.getVert_sub_one_ne_getVert_add_one (i := 2) (by omega)
    rcases hedge_zero h01 with hv0_eq | hv1_eq
    · rcases hedge_zero h12 with hv1_eq | hv2_eq
      · exact h01.ne (hv0_eq.trans hv1_eq.symm)
      · exact hinj02 (hv0_eq.trans hv2_eq.symm)
    · rcases hedge_zero h23 with hv2_eq | hv3_eq
      · exact h12.ne (hv1_eq.trans hv2_eq.symm)
      · exact hinj13 (hv1_eq.trans hv3_eq.symm)

private lemma exists_shift_avoiding_two {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    (hk : 2 ≤ k) (P : Fin k → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) (a b : R) :
    ∃ q : R, q ≠ 0 ∧ q ≠ a ∧ q ≠ b ∧ ∀ i, q ∈ P i := by
  have hne_bot : ∀ i : Fin k, ∃ c : R, c ∈ P i ∧ c ≠ 0 := fun i ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i :=
      if hi : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [hi, Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm hi⟩
    have hnotle : ¬ P i ≤ P j := hincomp hj.symm
    rw [IsConcreteLE.not_le_iff_exists] at hnotle
    obtain ⟨c, hcP, hcnot⟩ := hnotle
    exact ⟨c, hcP, fun h0 ↦ hcnot (h0 ▸ (P j).zero_mem)⟩
  choose c hcP hc0 using hne_bot
  let p : R := ∏ i : Fin k, c i
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc0 i
  have hp_mem : ∀ i : Fin k, p ∈ P i := fun i ↦ by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    change ∏ j : Fin k, c j ∈ P i
    rw [hr]
    exact (P i).mul_mem_right r (hcP i)
  let i₀ : Fin k := ⟨0, by omega⟩
  have hp1 : p ≠ 1 := fun h1 ↦
    (hP i₀).ne_top ((P i₀).eq_top_iff_one.mpr (h1 ▸ hp_mem i₀))
  have hp_neg1 : p ≠ -1 := fun hm1 ↦
    (hP i₀).ne_top ((P i₀).eq_top_iff_one.mpr
      (by simpa [hm1] using (P i₀).neg_mem (hp_mem i₀)))
  have hp2_0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hp3_0 : p ^ 3 ≠ 0 := pow_ne_zero 3 hp0
  have hp2_mem : ∀ i, p ^ 2 ∈ P i := fun i ↦ by
    simpa [sq] using (P i).mul_mem_left p (hp_mem i)
  have hp3_mem : ∀ i, p ^ 3 ∈ P i := fun i ↦ by
    rw [pow_succ']
    exact (P i).mul_mem_right (p ^ 2) (hp_mem i)
  have h12 : p ≠ p ^ 2 := fun h ↦ by
    have hmul : p * (p - 1) = 0 := by
      calc
        p * (p - 1) = p ^ 2 - p := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    exact hp1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp0))
  have h23 : p ^ 2 ≠ p ^ 3 := fun h ↦ by
    have hmul : p ^ 2 * (p - 1) = 0 := by
      calc
        p ^ 2 * (p - 1) = p ^ 3 - p ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    exact hp1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp2_0))
  have h13 : p ≠ p ^ 3 := fun h ↦ by
    have hmul : p * ((p - 1) * (p + 1)) = 0 := by
      calc
        p * ((p - 1) * (p + 1)) = p ^ 3 - p := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp0) with hsub | hadd
    · exact hp1 (sub_eq_zero.mp hsub)
    · exact hp_neg1 (eq_neg_of_add_eq_zero_left hadd)
  by_cases h1 : p ≠ a ∧ p ≠ b
  · exact ⟨p, hp0, h1.1, h1.2, hp_mem⟩
  · by_cases h2 : p ^ 2 ≠ a ∧ p ^ 2 ≠ b
    · exact ⟨p ^ 2, hp2_0, h2.1, h2.2, hp2_mem⟩
    · refine ⟨p ^ 3, hp3_0, ?_, ?_, hp3_mem⟩
      · intro h3a
        have hp_or : p = a ∨ p = b := by tauto
        have hp2_or : p ^ 2 = a ∨ p ^ 2 = b := by tauto
        rcases hp_or with rfl | rfl
        · exact h13 h3a.symm
        · rcases hp2_or with hp2a | hp2b
          · exact h23 (hp2a.trans h3a.symm)
          · exact h12 hp2b.symm
      · intro h3b
        have hp_or : p = a ∨ p = b := by tauto
        have hp2_or : p ^ 2 = a ∨ p ^ 2 = b := by tauto
        rcases hp_or with rfl | rfl
        · rcases hp2_or with hp2a | hp2b
          · exact h12 hp2a.symm
          · exact h23 (hp2b.trans h3b.symm)
        · exact h13 h3b.symm

/-- For an integral domain `R`, a family `P : Fin k → Ideal R` (`2 ≤ k`) of pairwise incomparable
prime ideals, and any `n : ℕ`, the induced subgraph `n-TG(R \ D)` on the complement of
`D = ⋃ i, P i` has extended girth in `{3, 4, ⊤}`. -/
theorem nTotalGraph_induce_compl_egirth_mem {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    (hk : 2 ≤ k) (P : Fin k → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) (n : ℕ) :
    ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))ᶜ).egirth ∈
      ({3, 4, ⊤} : Set ℕ∞) := by
  let D : Set R := ⋃ i, (P i : Set R)
  let H := (nTotalGraph R D n).induce Dᶜ
  by_cases hadj : ∃ u v : ↑Dᶜ, H.Adj u v
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy_adj⟩ := hadj
    rw [nTotalGraph_induce_adj] at hxy_adj
    obtain ⟨hxy, hxyD⟩ := hxy_adj
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hxyD
    obtain ⟨q, hq0, hq_yx, hq_xy, hq_mem⟩ :=
      exists_shift_avoiding_two hk P hP hincomp (y - x) (x - y)
    have hxq : x + q ∈ Dᶜ := fun hmem ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact hx (Set.mem_iUnion.mpr ⟨i, by simpa using (P i).sub_mem hi (hq_mem i)⟩)
    have hyq : y + q ∈ Dᶜ := fun hmem ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact hy (Set.mem_iUnion.mpr ⟨i, by simpa using (P i).sub_mem hi (hq_mem i)⟩)
    obtain ⟨cx, hcx⟩ := sub_dvd_pow_sub_pow (x + q) x n
    obtain ⟨cy, hcy⟩ := sub_dvd_pow_sub_pow (y + q) y n
    have hpow_x : (x + q) ^ n - x ^ n ∈ P i₀ :=
      hcx ▸ (P i₀).mul_mem_right cx (by simpa using hq_mem i₀)
    have hpow_y : (y + q) ^ n - y ^ n ∈ P i₀ :=
      hcy ▸ (P i₀).mul_mem_right cy (by simpa using hq_mem i₀)
    let v₀ : ↑Dᶜ := ⟨x, hx⟩
    let v₁ : ↑Dᶜ := ⟨y, hy⟩
    let v₂ : ↑Dᶜ := ⟨x + q, hxq⟩
    let v₃ : ↑Dᶜ := ⟨y + q, hyq⟩
    have hadj01 : H.Adj v₀ v₁ := (nTotalGraph_induce_adj).mpr ⟨hxy, hxyD⟩
    have hadj12 : H.Adj v₁ v₂ := by
      rw [nTotalGraph_induce_adj]
      refine ⟨fun h ↦ hq_yx ?_, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      · dsimp only [v₁, v₂] at h
        exact eq_sub_iff_add_eq'.mpr h.symm
      · exact (by ring : y ^ n + (x + q) ^ n = (x ^ n + y ^ n) + ((x + q) ^ n - x ^ n)) ▸
          (P i₀).add_mem hi₀ hpow_x
    have hadj23 : H.Adj v₂ v₃ := by
      rw [nTotalGraph_induce_adj]
      refine ⟨fun h ↦ hxy (add_right_cancel h), Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      exact (by ring : (x + q) ^ n + (y + q) ^ n =
          ((x ^ n + y ^ n) + ((x + q) ^ n - x ^ n)) + ((y + q) ^ n - y ^ n)) ▸
        (P i₀).add_mem ((P i₀).add_mem hi₀ hpow_x) hpow_y
    have hadj30 : H.Adj v₃ v₀ := by
      rw [nTotalGraph_induce_adj]
      refine ⟨fun h ↦ hq_xy ?_, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      · dsimp only [v₃, v₀] at h
        exact eq_sub_iff_add_eq'.mpr h
      · exact (by ring : (y + q) ^ n + x ^ n = (x ^ n + y ^ n) + ((y + q) ^ n - y ^ n)) ▸
          (P i₀).add_mem hi₀ hpow_y
    have hc := isCycle_of_four hadj01 hadj12 hadj23 hadj30
      (fun h ↦ hq0 (add_eq_left.mp (congrArg Subtype.val h).symm))
      (fun h ↦ hq0 (add_eq_left.mp (congrArg Subtype.val h).symm))
    have hle4 : H.egirth ≤ 4 := by simpa using hc.egirth_le_length
    have hge3 : 3 ≤ H.egirth := H.three_le_egirth
    cases hg : H.egirth with
    | top =>
      rw [hg] at hle4
      exact absurd hle4 (by simp)
    | coe g =>
      rw [hg] at hle4 hge3
      have hg4 : g ≤ 4 := by exact_mod_cast hle4
      have hg3 : 3 ≤ g := by exact_mod_cast hge3
      rcases (by omega : g = 3 ∨ g = 4) with rfl | rfl <;> simp
  · push Not at hadj
    have hacyc : H.IsAcyclic := fun a w hw ↦
      hadj (w.getVert 0) (w.getVert 1) (w.adj_getVert_succ (by have := hw.three_le_length; omega))
    change H.egirth ∈ ({3, 4, ⊤} : Set ℕ∞)
    simp [egirth_eq_top.mpr hacyc]

end SubgraphGirth

end Papers.arxiv_2601_10845
