module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, Zoltán Lóránt Nagy,
   "Small complete 3-term progression free sets in cyclic groups and vector spaces",
   arXiv:2606.30186, https://arxiv.org/abs/2606.30186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Papers.arxiv_2606_30186.Defs
import PaperLib.NumberTheory.ExponentialSum.QuadraticCharSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint-Midpoint Complete Sets and Subfield Quadratic Graphs

This module formalizes endpoint-midpoint complete `3`-AP-free sets, their direct-product
saturation theorem with arbitrary complete `3`-AP-free sets, the general quadratic graph criterion
for anisotropic surjective homogeneous quadratic maps in characteristic different from `2`, and
the finite-field subfield quadratic graph construction via Weil's bound for quadratic character
sums, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30186.EndpointMidpointComplete`: `3`-AP-free subsets `A ⊆ G` covering every
  outside point `x ∉ A` both as an endpoint `x = 2 • a - b` and as a midpoint `2 • x = c + d` of
  distinct elements of `A`.
* `Papers.arxiv_2606_30186.EndpointMidpointComplete.prod_completeThreeAPFree`: if `A ⊆ G` is
  endpoint-midpoint complete and `B ⊆ H` is complete `3`-AP-free, then `A ×ˢ B ⊆ G × H` is
  complete `3`-AP-free.
* `Papers.arxiv_2606_30186.quadraticGraph`,
  `Papers.arxiv_2606_30186.completeTwoMinusOneAvoiding_quadraticGraph`, and
  `Papers.arxiv_2606_30186.endpointMidpointComplete_quadraticGraph`: the graph
  `{(u, Q u) | u : U}` of an anisotropic surjective quadratic map `Q : QuadraticMap F U W` over a
  field `F` with `ringChar F ≠ 2` is both complete `(2, -1)`-avoiding and endpoint-midpoint
  complete.
* `Papers.arxiv_2606_30186.subfieldQuadraticMap`,
  `Papers.arxiv_2606_30186.subfieldQuadraticMap_anisotropic`,
  `Papers.arxiv_2606_30186.subfieldQuadraticMap_surjective`,
  `Papers.arxiv_2606_30186.endpointMidpointComplete_subfieldQuadraticGraph`, and
  `Papers.arxiv_2606_30186.exists_endpointMidpointComplete_fin_vec`: the subfield quadratic map
  `Q(x, s) = x ^ 2 - δ * s ^ 2` for a nonsquare `δ ∈ E` over an odd-degree finite field extension
  `E / T` with `(2 * [E : T] - 1) ^ 2 < |T|` is anisotropic and surjective, yielding an
  endpoint-midpoint complete `3`-AP-free subset of `𝔽_p^{k(2L + 1)}` of cardinality
  `p^{k(L + 1)}`.

## Source correspondence

`june_29.tex` (`arXiv:2606.30186`):
* Section 4.1 (`june_29.tex:724-738`): `EndpointMidpointComplete`.
* `\label{lem:twosided-product}` (`june_29.tex:739-766`):
  `EndpointMidpointComplete.prod_completeThreeAPFree`.
* Section 4.2 (`june_29.tex:768-788`): `quadraticGraph` and `quadraticMap_add_add_sub`.
* `\label{lem:quadratic-graph-twosided}` (`june_29.tex:792-855`):
  `completeTwoMinusOneAvoiding_quadraticGraph` and `endpointMidpointComplete_quadraticGraph`.
* `\label{thm:subfieldflag}` (`june_29.tex:863-949`): `subfieldQuadraticMap`,
  `subfieldQuadraticMap_anisotropic`, `subfieldQuadraticMap_surjective`,
  `endpointMidpointComplete_subfieldQuadraticGraph`, and
  `exists_endpointMidpointComplete_fin_vec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30186

/-! ### Endpoint-midpoint complete sets and products -/

/-- A subset `A` of an additive commutative group `G` is endpoint-midpoint complete if it avoids
three-distinct-element `3`-term arithmetic progressions and every outside element `x ∉ A` is
represented both as an endpoint `x = 2 • a - b` and as a midpoint `2 • x = c + d` of distinct
elements of `A`. -/
def EndpointMidpointComplete {G : Type*} [AddCommGroup G] (A : Set G) : Prop :=
  DistinctThreeAPFree A ∧
    ∀ x ∉ A,
      (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b) ∧
        (∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ 2 • x = c + d)

theorem endpointMidpointComplete_def {G : Type*} [AddCommGroup G] (A : Set G) :
    EndpointMidpointComplete A ↔
      DistinctThreeAPFree A ∧
        ∀ x ∉ A,
          (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b) ∧
            (∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ 2 • x = c + d) := by
  rfl

theorem endpointMidpointComplete_iff {G : Type*} [AddCommGroup G] {A : Set G} :
    EndpointMidpointComplete A ↔
      DistinctThreeAPFree A ∧
        ∀ x ∉ A,
          (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b) ∧
            (∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ 2 • x = c + d) := by
  rfl

/-- Every endpoint-midpoint complete set avoids three-distinct-element `3`-term arithmetic
progressions. -/
theorem EndpointMidpointComplete.distinctThreeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : EndpointMidpointComplete A) : DistinctThreeAPFree A := by
  rw [endpointMidpointComplete_iff] at hA
  exact hA.1

/-- Endpoint representation of any outside element for an endpoint-midpoint complete set. -/
theorem EndpointMidpointComplete.exists_endpoint {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : EndpointMidpointComplete A) {x : G} (hx : x ∉ A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b := by
  rw [endpointMidpointComplete_iff] at hA
  exact (hA.2 x hx).1

/-- Midpoint representation of any outside element for an endpoint-midpoint complete set. -/
theorem EndpointMidpointComplete.exists_midpoint {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : EndpointMidpointComplete A) {x : G} (hx : x ∉ A) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ 2 • x = c + d := by
  rw [endpointMidpointComplete_iff] at hA
  exact (hA.2 x hx).2

/-- Every endpoint-midpoint complete set is complete `3`-AP-free. -/
theorem EndpointMidpointComplete.completeThreeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : EndpointMidpointComplete A) : CompleteThreeAPFree A := by
  rw [completeThreeAPFree_iff_coverage]
  exact ⟨hA.distinctThreeAPFree, fun x hx ↦ Or.inl (hA.exists_endpoint hx)⟩

/-- In a finite additive commutative group of odd order, every endpoint-midpoint complete set is
complete `(2, -1)`-avoiding. -/
theorem EndpointMidpointComplete.completeTwoMinusOneAvoiding_of_odd_card {G : Type*}
    [AddCommGroup G] (hodd : Odd (Nat.card G)) {A : Set G} (hA : EndpointMidpointComplete A) :
    CompleteTwoMinusOneAvoiding A := by
  rw [completeTwoMinusOneAvoiding_def,
    isTwoMinusOneAvoiding_iff_distinctThreeAPFree_of_odd_card hodd]
  refine ⟨hA.distinctThreeAPFree, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ A
  · exact Or.inl hx
  · exact Or.inr (mem_twoSubSet_iff.mpr (hA.exists_endpoint hx))

/-- Invariance of `EndpointMidpointComplete` under additive equivalences. -/
theorem EndpointMidpointComplete.image_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {A : Set G} :
    EndpointMidpointComplete (e '' A) ↔ EndpointMidpointComplete A := by
  rw [endpointMidpointComplete_iff, endpointMidpointComplete_iff,
    DistinctThreeAPFree.image_addEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hex : e x ∉ e '' A := fun ⟨z, hz, hzx⟩ ↦ hx (e.injective hzx ▸ hz)
    obtain ⟨⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, hab', hend⟩,
      ⟨c', ⟨c, hc, rfl⟩, d', ⟨d, hd, rfl⟩, hcd', hmid⟩⟩ := h (e x) hex
    refine ⟨⟨a, ha, b, hb, fun hEq ↦ hab' (congrArg e hEq), ?_⟩,
      ⟨c, hc, d, hd, fun hEq ↦ hcd' (congrArg e hEq), ?_⟩⟩
    · apply e.injective
      simpa [map_sub, map_nsmul] using hend
    · apply e.injective
      simpa [map_add, map_nsmul] using hmid
  · have hx : e.symm y ∉ A := fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩
    obtain ⟨⟨a, ha, b, hb, hab, hend⟩, ⟨c, hc, d, hd, hcd, hmid⟩⟩ := h (e.symm y) hx
    refine ⟨⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun hEq ↦ hab (e.injective hEq), ?_⟩,
      ⟨e c, ⟨c, hc, rfl⟩, e d, ⟨d, hd, rfl⟩, fun hEq ↦ hcd (e.injective hEq), ?_⟩⟩
    · calc
        y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (2 • a - b) := congrArg e hend
        _ = 2 • e a - e b := by simp [map_sub, map_nsmul]
    · calc
        2 • y = e (2 • e.symm y) := by simp [map_nsmul]
        _ = e (c + d) := congrArg e hmid
        _ = e c + e d := map_add e c d

/-- The Cartesian product of an endpoint-midpoint complete set `A ⊆ G` and a complete `3`-AP-free
set `B ⊆ H` is complete `3`-AP-free in `G × H`. -/
theorem EndpointMidpointComplete.prod_completeThreeAPFree {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] {A : Set G} {B : Set H} (hA : EndpointMidpointComplete A)
    (hB : CompleteThreeAPFree B) :
    CompleteThreeAPFree (A ×ˢ B) := by
  rw [completeThreeAPFree_iff_coverage]
  refine ⟨hA.distinctThreeAPFree.prod hB.distinctThreeAPFree, ?_⟩
  rintro ⟨x, y⟩ hxy
  have hBcov := (completeThreeAPFree_iff_coverage.mp hB).2
  by_cases hx : x ∈ A
  · have hy : y ∉ B := fun hyB ↦ hxy ⟨hx, hyB⟩
    rcases hBcov y hy with ⟨b₁, hb₁, b₂, hb₂, hbne, hy_eq⟩ | ⟨b₁, hb₁, b₂, hb₂, hbne, hy_eq⟩
    · left
      refine ⟨(x, b₁), ⟨hx, hb₁⟩, (x, b₂), ⟨hx, hb₂⟩,
        fun hEq ↦ hbne (congrArg Prod.snd hEq), Prod.ext ?_ hy_eq⟩
      simp [two_nsmul]
    · right
      refine ⟨(x, b₁), ⟨hx, hb₁⟩, (x, b₂), ⟨hx, hb₂⟩,
        fun hEq ↦ hbne (congrArg Prod.snd hEq), Prod.ext ?_ hy_eq⟩
      simp [two_nsmul]
  · by_cases hy : y ∈ B
    · obtain ⟨a₁, ha₁, a₂, ha₂, hane, hx_eq⟩ := hA.exists_endpoint hx
      left
      refine ⟨(a₁, y), ⟨ha₁, hy⟩, (a₂, y), ⟨ha₂, hy⟩,
        fun hEq ↦ hane (congrArg Prod.fst hEq), Prod.ext hx_eq ?_⟩
      simp [two_nsmul]
    · rcases hBcov y hy with ⟨b₁, hb₁, b₂, hb₂, hbne, hy_eq⟩ | ⟨b₁, hb₁, b₂, hb₂, hbne, hy_eq⟩
      · obtain ⟨a₁, ha₁, a₂, ha₂, hane, hx_eq⟩ := hA.exists_endpoint hx
        left
        exact ⟨(a₁, b₁), ⟨ha₁, hb₁⟩, (a₂, b₂), ⟨ha₂, hb₂⟩,
          fun hEq ↦ hane (congrArg Prod.fst hEq), Prod.ext hx_eq hy_eq⟩
      · obtain ⟨a₁, ha₁, a₂, ha₂, hane, hx_eq⟩ := hA.exists_midpoint hx
        right
        exact ⟨(a₁, b₁), ⟨ha₁, hb₁⟩, (a₂, b₂), ⟨ha₂, hb₂⟩,
          fun hEq ↦ hane (congrArg Prod.fst hEq), Prod.ext hx_eq hy_eq⟩

/-! ### Quadratic graphs and the quadratic graph criterion -/

/-- The graph `{(u, Q u) | u : U} ⊆ U × W` of a homogeneous quadratic map
`Q : QuadraticMap F U W`. -/
def quadraticGraph {F U W : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] (Q : QuadraticMap F U W) : Set (U × W) :=
  {p : U × W | p.2 = Q p.1}

theorem quadraticGraph_def {F U W : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] (Q : QuadraticMap F U W) :
    quadraticGraph Q = {p : U × W | p.2 = Q p.1} := by
  rfl

@[simp, grind =]
theorem mem_quadraticGraph_iff {F U W : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {Q : QuadraticMap F U W} {p : U × W} :
    p ∈ quadraticGraph Q ↔ p.2 = Q p.1 := by
  rfl

/-- Description of `quadraticGraph Q` as the range of `u ↦ (u, Q u)`. -/
theorem quadraticGraph_eq_range {F U W : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] (Q : QuadraticMap F U W) :
    quadraticGraph Q = Set.range fun u : U ↦ (u, Q u) := by
  ext ⟨u, y⟩
  simp [eq_comm]

/-- Parallelogram identity `Q (u + t) + Q (u - t) = 2 • Q u + 2 • Q t` for a quadratic map. -/
theorem quadraticMap_add_add_sub {F U W : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] (Q : QuadraticMap F U W) (u t : U) :
    Q (u + t) + Q (u - t) = 2 • Q u + 2 • Q t := by
  rw [sub_eq_add_neg, QuadraticMap.map_add Q u t, QuadraticMap.map_add Q u (-t),
    Q.map_neg, QuadraticMap.polar_neg_right, two_nsmul, two_nsmul]
  abel

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Semiring F] [Nontrivial F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  apply hchar
  have hdvd : ringChar F ∣ 2 := by
    simpa using (ringChar.spec F 2).mp h2
  have hchar_ne_one : ringChar F ≠ 1 := by
    intro h1
    have h01 : (1 : F) = 0 := by simpa [h1] using ringChar.Nat.cast_ringChar (R := F)
    exact one_ne_zero h01
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact (hchar_ne_one h).elim
  · exact h

private theorem two_nsmul_eq_zero_iff_of_ringChar_ne_two {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] (hchar : ringChar F ≠ 2) {w : W} :
    2 • w = 0 ↔ w = 0 := by
  constructor
  · intro h2w
    rw [← Nat.cast_smul_eq_nsmul F 2 w, Nat.cast_ofNat] at h2w
    exact (smul_eq_zero.mp h2w).resolve_left (two_ne_zero_of_ringChar_ne_two hchar)
  · rintro rfl
    simp

/-- Over a field `F` with `ringChar F ≠ 2`, the graph of any anisotropic quadratic map
`Q : QuadraticMap F U W` is `(2, -1)`-avoiding. -/
theorem isTwoMinusOneAvoiding_quadraticGraph {F U W : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup W] [Module F W] (hchar : ringChar F ≠ 2)
    (Q : QuadraticMap F U W) (haniso : Q.Anisotropic) :
    IsTwoMinusOneAvoiding (quadraticGraph Q) := by
  rw [isTwoMinusOneAvoiding_iff_forall]
  rintro ⟨u, y₁⟩ hu ⟨v, y₂⟩ hv huv hmem
  rw [mem_quadraticGraph_iff] at hu hv hmem
  change y₁ = Q u at hu
  change y₂ = Q v at hv
  subst y₁ y₂
  have hfst : (2 • (u, Q u) - (v, Q v)).1 = 2 • u - v := rfl
  have hsnd : (2 • (u, Q u) - (v, Q v)).2 = 2 • Q u - Q v := rfl
  rw [hfst, hsnd] at hmem
  set t : U := u - v
  have hv_eq : v = u - t := by simp [t]
  have hw_eq : 2 • u - v = u + t := by
    simp only [t, two_nsmul]
    abel
  rw [hw_eq, hv_eq] at hmem
  have hsum : Q (u + t) + Q (u - t) = 2 • Q u := by
    rw [← hmem]
    abel
  have hpar := quadraticMap_add_add_sub Q u t
  have h2Qt : 2 • Q t = 0 := by
    have : 2 • Q u + 2 • Q t = 2 • Q u + 0 := by
      rw [← hpar, hsum, add_zero]
    exact add_left_cancel this
  have hQt : Q t = 0 := (two_nsmul_eq_zero_iff_of_ringChar_ne_two hchar).mp h2Qt
  have ht0 : t = 0 := haniso t hQt
  have huv_eq : u = v := sub_eq_zero.mp ht0
  exact huv (Prod.ext huv_eq (congrArg Q huv_eq))

/-- Over a field `F` with `ringChar F ≠ 2`, the graph of an anisotropic surjective quadratic map
`Q : QuadraticMap F U W` is complete `(2, -1)`-avoiding. -/
theorem completeTwoMinusOneAvoiding_quadraticGraph {F U W : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup W] [Module F W] (hchar : ringChar F ≠ 2)
    (Q : QuadraticMap F U W) (haniso : Q.Anisotropic) (hsurj : Function.Surjective Q) :
    CompleteTwoMinusOneAvoiding (quadraticGraph Q) := by
  rw [completeTwoMinusOneAvoiding_def]
  refine ⟨isTwoMinusOneAvoiding_quadraticGraph hchar Q haniso, Set.eq_univ_iff_forall.mpr ?_⟩
  rintro ⟨u, y⟩
  by_cases hmem : (u, y) ∈ quadraticGraph Q
  · exact Or.inl hmem
  · right
    rw [mem_twoSubSet_iff]
    rw [mem_quadraticGraph_iff] at hmem
    set h : W := y - Q u
    have hh : h ≠ 0 := sub_ne_zero.mpr hmem
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    obtain ⟨t, ht⟩ := hsurj (-((2 : F)⁻¹ • h))
    have ht_ne : t ≠ 0 := by
      rintro rfl
      rw [Q.map_zero] at ht
      have hinv : (2 : F)⁻¹ • h = 0 := neg_eq_zero.mp ht.symm
      exact hh ((smul_eq_zero.mp hinv).resolve_left (inv_ne_zero h2))
    refine ⟨(u + t, Q (u + t)), rfl, (u + 2 • t, Q (u + 2 • t)), rfl, ?_, ?_⟩
    · intro hEq
      have hfst : u + t = u + 2 • t := congrArg Prod.fst hEq
      have ht2 : t = t + t := by simpa [two_nsmul] using add_left_cancel hfst
      exact ht_ne (add_left_cancel (ht2.symm.trans (add_zero t).symm))
    · refine Prod.ext ?_ ?_
      · have hfst :
            (2 • (u + t, Q (u + t)) - (u + 2 • t, Q (u + 2 • t))).1 = 2 • (u + t) - (u + 2 • t) :=
          rfl
        rw [hfst, two_nsmul]
        abel
      · simp only [Prod.snd_sub, Prod.smul_snd]
        have hpar := quadraticMap_add_add_sub Q (u + t) t
        have hu2t : u + t + t = u + 2 • t := by rw [two_nsmul, add_assoc]
        have hut : u + t - t = u := add_sub_cancel_right u t
        rw [hu2t, hut] at hpar
        have hcalc : 2 • Q (u + t) - Q (u + 2 • t) = Q u - 2 • Q t := by
          calc
            2 • Q (u + t) - Q (u + 2 • t)
                = (2 • Q (u + t) + 2 • Q t) - Q (u + 2 • t) - 2 • Q t := by abel
            _ = (Q (u + 2 • t) + Q u) - Q (u + 2 • t) - 2 • Q t := by rw [← hpar]
            _ = Q u - 2 • Q t := by abel
        have h2Qt : 2 • Q t = -h := by
          rw [ht, ← Nat.cast_smul_eq_nsmul F, smul_neg, smul_smul, Nat.cast_ofNat,
            mul_inv_cancel₀ h2, one_smul]
        rw [hcalc, h2Qt, sub_neg_eq_add]
        simp [h]

/-- **Quadratic graph criterion**: over a field `F` with `ringChar F ≠ 2`, the graph of an
anisotropic surjective quadratic map `Q : QuadraticMap F U W` is endpoint-midpoint complete. -/
theorem endpointMidpointComplete_quadraticGraph {F U W : Type*} [Field F] [AddCommGroup U]
    [Module F U] [AddCommGroup W] [Module F W] (hchar : ringChar F ≠ 2)
    (Q : QuadraticMap F U W) (haniso : Q.Anisotropic) (hsurj : Function.Surjective Q) :
    EndpointMidpointComplete (quadraticGraph Q) := by
  have hcomp := completeTwoMinusOneAvoiding_quadraticGraph hchar Q haniso hsurj
  rw [endpointMidpointComplete_iff]
  refine ⟨hcomp.isTwoMinusOneAvoiding.distinctThreeAPFree, ?_⟩
  rintro ⟨u, y⟩ hmem
  refine ⟨mem_twoSubSet_iff.mp (hcomp.mem_twoSubSet_of_notMem hmem), ?_⟩
  rw [mem_quadraticGraph_iff] at hmem
  set h : W := y - Q u
  have hh : h ≠ 0 := sub_ne_zero.mpr hmem
  obtain ⟨t, ht⟩ := hsurj h
  have ht_ne : t ≠ 0 := by
    rintro rfl
    exact hh (ht.symm.trans Q.map_zero)
  refine ⟨(u + t, Q (u + t)), rfl, (u - t, Q (u - t)), rfl, ?_, ?_⟩
  · intro hEq
    have hfst : u + t = u - t := congrArg Prod.fst hEq
    have h2t : 2 • t = 0 := by
      rw [two_nsmul]
      calc
        t + t = (u + t) - (u - t) := by abel
        _ = 0 := sub_eq_zero.mpr hfst
    exact ht_ne ((two_nsmul_eq_zero_iff_of_ringChar_ne_two hchar).mp h2t)
  · refine Prod.ext ?_ ?_
    · have hfst : (2 • (u, y)).1 = 2 • u := rfl
      have hadd : ((u + t, Q (u + t)) + (u - t, Q (u - t))).1 = (u + t) + (u - t) := rfl
      rw [hfst, hadd, two_nsmul]
      abel
    · have hsnd : (2 • (u, y)).2 = 2 • y := rfl
      have hadd : ((u + t, Q (u + t)) + (u - t, Q (u - t))).2 = Q (u + t) + Q (u - t) := rfl
      rw [hsnd, hadd, quadraticMap_add_add_sub, ht]
      simp only [h, two_nsmul]
      abel

/-! ### Subfield quadratic graph construction -/

/-- The subfield quadratic map `Q(x, s) = x ^ 2 - δ * (algebraMap T E s) ^ 2` on `E × T` taking
values in `E`, for a commutative ring extension `E / T` and `δ : E`. -/
def subfieldQuadraticMap (T E : Type*) [CommRing T] [CommRing E] [Algebra T E] (δ : E) :
    QuadraticMap T (E × T) E where
  toFun p := p.1 ^ 2 - δ * algebraMap T E p.2 ^ 2
  toFun_smul a p := by
    simp only [Prod.smul_fst, Prod.smul_snd]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul]
    ring
  exists_companion' :=
    ⟨LinearMap.mk₂ T
        (fun p q : E × T ↦ 2 * (p.1 * q.1 - δ * algebraMap T E (p.2 * q.2)))
        (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
        (fun a p q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd]
          simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul]
          ring)
        (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
        (fun a p q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd]
          simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul]
          ring),
      fun p q ↦ by
        simp only [LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add, map_add, map_mul]
        ring⟩

@[simp, grind =]
theorem subfieldQuadraticMap_apply {T E : Type*} [CommRing T] [CommRing E] [Algebra T E]
    (δ : E) (p : E × T) :
    subfieldQuadraticMap T E δ p = p.1 ^ 2 - δ * algebraMap T E p.2 ^ 2 := by
  rfl

theorem subfieldQuadraticMap_def {T E : Type*} [CommRing T] [CommRing E] [Algebra T E]
    (δ : E) :
    ⇑(subfieldQuadraticMap T E δ) = fun p : E × T ↦ p.1 ^ 2 - δ * algebraMap T E p.2 ^ 2 := by
  ext p
  exact subfieldQuadraticMap_apply δ p

/-- For any nonsquare `δ` in a field extension `E / T`, the subfield quadratic map
`(x, s) ↦ x ^ 2 - δ * s ^ 2` is anisotropic. -/
theorem subfieldQuadraticMap_anisotropic {T E : Type*} [Field T] [Field E] [Algebra T E]
    {δ : E} (hδ : ¬ IsSquare δ) :
    (subfieldQuadraticMap T E δ).Anisotropic := by
  rintro ⟨x, s⟩ hq
  simp only [subfieldQuadraticMap_apply, sub_eq_zero] at hq
  by_cases hs : s = 0
  · subst hs
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sq_eq_zero_iff] at hq
    exact Prod.ext hq rfl
  · exfalso
    have hsE : algebraMap T E s ≠ 0 := (map_ne_zero (algebraMap T E)).mpr hs
    refine hδ ⟨x / algebraMap T E s, ?_⟩
    rw [div_mul_div_comm, ← sq, ← sq, hq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hsE)]

private theorem ringChar_eq_of_algebra {T E : Type*} [Field T] [Field E] [Algebra T E] :
    ringChar E = ringChar T := by
  have : CharP T (ringChar T) := ringChar.charP T
  exact ringChar.eq_iff.mpr (charP_of_injective_algebraMap' T (ringChar T))

private theorem quadraticChar_eq_quadraticChar_norm {T E : Type*} [Field T] [Fintype T]
    [DecidableEq T] [Field E] [Fintype E] [DecidableEq E] [Algebra T E]
    (hchar : ringChar T ≠ 2) (z : E) :
    quadraticChar E z = quadraticChar T (Algebra.norm T z) := by
  by_cases hz : z = 0
  · subst hz
    simp [Algebra.norm_zero]
  have hcharE : ringChar E ≠ 2 := by
    rw [ringChar_eq_of_algebra (T := T)]
    exact hchar
  have hnorm_eq :
      algebraMap T E (Algebra.norm T z) = z ^ ((Fintype.card E - 1) / (Fintype.card T - 1)) := by
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.algebraMap_norm_eq_pow (K := T) (K' := E) (x := z)
  have hnorm_ne : Algebra.norm T z ≠ 0 := by
    intro h0
    apply pow_ne_zero ((Fintype.card E - 1) / (Fintype.card T - 1)) hz
    rw [← hnorm_eq, h0, map_zero]
  have hdvd : Fintype.card T - 1 ∣ Fintype.card E - 1 := by
    rw [Module.card_eq_pow_finrank (K := T) (V := E)]
    simpa using Nat.sub_one_dvd_pow_sub_one (Fintype.card T) (Module.finrank T E)
  have hmul :
      ((Fintype.card E - 1) / (Fintype.card T - 1)) * (Fintype.card T - 1) =
        Fintype.card E - 1 :=
    Nat.div_mul_cancel hdvd
  have hT_odd : Fintype.card T % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hE_odd : Fintype.card E % 2 = 1 := FiniteField.odd_card_of_char_ne_two hcharE
  have hT1 : Fintype.card T - 1 = 2 * (Fintype.card T / 2) := by omega
  have hE1 : Fintype.card E - 1 = 2 * (Fintype.card E / 2) := by omega
  have hdiv :
      Fintype.card E / 2 =
        ((Fintype.card E - 1) / (Fintype.card T - 1)) * (Fintype.card T / 2) := by
    have hmul' :
        ((Fintype.card E - 1) / (Fintype.card T - 1)) * (2 * (Fintype.card T / 2)) =
          2 * (Fintype.card E / 2) := by
      rw [← hT1, ← hE1]
      exact hmul
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc
      2 * (Fintype.card E / 2)
          = ((Fintype.card E - 1) / (Fintype.card T - 1)) * (2 * (Fintype.card T / 2)) :=
        hmul'.symm
      _ = 2 * (((Fintype.card E - 1) / (Fintype.card T - 1)) * (Fintype.card T / 2)) := by
        ring
  rw [quadraticChar_eq_pow_of_char_ne_two hcharE hz,
    quadraticChar_eq_pow_of_char_ne_two hchar hnorm_ne]
  have hpow :
      z ^ (Fintype.card E / 2) = algebraMap T E (Algebra.norm T z ^ (Fintype.card T / 2)) := by
    rw [hdiv, pow_mul, ← hnorm_eq, map_pow]
  have hiff :
      z ^ (Fintype.card E / 2) = 1 ↔ Algebra.norm T z ^ (Fintype.card T / 2) = 1 := by
    rw [hpow, ← (algebraMap T E).map_one, (algebraMap T E).injective.eq_iff]
  simp [hiff]

private theorem fixed_by_frob_mem_range {T E : Type*} [Field T] [Fintype T] [Field E]
    [Algebra T E] {c : E} (hc : c ^ Fintype.card T = c) :
    ∃ t : T, algebraMap T E t = c := by
  classical
  let q : ℕ := Fintype.card T
  have hq1 : 1 < q := Fintype.one_lt_card
  let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hPdeg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq1
  let S₁ : Finset E := Finset.univ.image (algebraMap T E)
  let S₂ : Finset E := P.roots.toFinset
  have hsub : S₁ ⊆ S₂ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, FiniteField.pow_card t]
  have hcard1 : S₁.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap T E).injective, Finset.card_univ]
  have hcard2 : S₂.card ≤ q := by
    calc
      S₂.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hPdeg
  have hEq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hcard1]; exact hcard2)
  have hcS2 : c ∈ S₂ := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact hc
  have hcS1 : c ∈ S₁ := hEq ▸ hcS2
  rcases Finset.mem_image.mp hcS1 with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

private theorem algebraMap_norm_eq_prod_frob {T E : Type*} [Field T] [Fintype T]
    [Field E] [Finite E] [Algebra T E] (z : E) :
    algebraMap T E (Algebra.norm T z) =
      ∏ i ∈ Finset.range (Module.finrank T E),
        (FiniteField.frobeniusAlgEquivOfAlgebraic T E ^ i) z := by
  cases nonempty_fintype E
  rw [Algebra.norm_eq_prod_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow T E).prod_comp]
  exact Fin.prod_univ_eq_prod_range
    (fun i ↦ (FiniteField.frobeniusAlgEquivOfAlgebraic T E ^ i) z) (Module.finrank T E)

private theorem natDegree_C_add_C_mul_X_sq {E : Type*} [Field E] (a : E) {b : E} (hb : b ≠ 0) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2).natDegree = 2 := by
  rw [add_comm]
  have hdeg1 : (Polynomial.C b * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 b hb
  have hdeg0 : (Polynomial.C a).natDegree < (Polynomial.C b * Polynomial.X ^ 2).natDegree := by
    rw [Polynomial.natDegree_C, hdeg1]
    decide
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg0, hdeg1]

private theorem separable_X_sq_sub_C {E : Type*} [Field E] (hcharE : ringChar E ≠ 2) {β : E}
    (hβ : β ≠ 0) :
    Polynomial.Separable (Polynomial.X ^ 2 - Polynomial.C β : Polynomial E) := by
  rw [Polynomial.separable_def]
  have h2E : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hcharE
  refine ⟨-Polynomial.C β⁻¹, Polynomial.C ((2 * β)⁻¹) * Polynomial.X, ?_⟩
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  calc
    -Polynomial.C β⁻¹ * (Polynomial.X ^ 2 - Polynomial.C β) +
        Polynomial.C ((2 * β)⁻¹) * Polynomial.X * (Polynomial.C (↑2 : E) * Polynomial.X ^ (2 - 1))
      = (Polynomial.C ((2 * β)⁻¹ * 2) - Polynomial.C β⁻¹) * Polynomial.X ^ 2 +
          Polynomial.C (β⁻¹ * β) := by
          simp only [Nat.reduceSub, pow_one, Polynomial.C_mul]
          ring
    _ = 1 := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h2E, mul_one, sub_self, zero_mul, zero_add,
            inv_mul_cancel₀ hβ, map_one]

private theorem norm_poly_not_isSquare {T E : Type*} [Field T] [Finite T] [Field E] [Finite E]
    [Algebra T E] (hchar : ringChar T ≠ 2) (hodd : Odd (Module.finrank T E))
    {h δ : E} (hh : h ≠ 0) (hδ0 : δ ≠ 0) :
    ∃ Fh : Polynomial T,
      Fh.natDegree = 2 * Module.finrank T E ∧
      Fh.leadingCoeff ≠ 0 ∧
      ¬ IsSquare (Polynomial.C Fh.leadingCoeff⁻¹ * Fh) ∧
      ∀ s : T, Fh.eval s = Algebra.norm T (h + δ * algebraMap T E s ^ 2) := by
  classical
  cases nonempty_fintype T
  cases nonempty_fintype E
  let L : ℕ := Module.finrank T E
  let frob : E ≃ₐ[T] E := FiniteField.frobeniusAlgEquivOfAlgebraic T E
  have hL_pos : 0 < L := Module.finrank_pos
  have hcharE : ringChar E ≠ 2 := by
    rw [ringChar_eq_of_algebra (T := T)]
    exact hchar
  let g : ℕ → Polynomial E := fun i ↦
    Polynomial.C ((frob ^ i) h) + Polynomial.C ((frob ^ i) δ) * Polynomial.X ^ 2
  let G : Polynomial E := ∏ i ∈ Finset.range L, g i
  have hfrob_pow_L : frob ^ L = 1 := by
    have hord : orderOf frob = L := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic T E
    rw [← hord, pow_orderOf_eq_one]
  have hg_L : g L = g 0 := by
    simp only [g, hfrob_pow_L, AlgEquiv.one_apply, pow_zero]
  have hG_frob : G.map frob.toRingHom = G := by
    simp only [G, Polynomial.map_prod]
    have hstep : ∀ i : ℕ, (g i).map frob.toRingHom = g (i + 1) := by
      intro i
      simp only [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      have hf1 : frob.toRingHom ((frob ^ i) h) = (frob ^ (i + 1)) h := by
        change frob ((frob ^ i) h) = (frob ^ (i + 1)) h
        rw [pow_succ', AlgEquiv.mul_apply]
      have hf2 : frob.toRingHom ((frob ^ i) δ) = (frob ^ (i + 1)) δ := by
        change frob ((frob ^ i) δ) = (frob ^ (i + 1)) δ
        rw [pow_succ', AlgEquiv.mul_apply]
      rw [hf1, hf2]
    calc
      ∏ i ∈ Finset.range L, (g i).map frob.toRingHom
          = ∏ i ∈ Finset.range L, g (i + 1) := Finset.prod_congr rfl fun i _ ↦ hstep i
      _ = (∏ i ∈ Finset.range (L - 1), g (i + 1)) * g L := by
          have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
          conv_lhs => rw [← hL1, Finset.prod_range_succ]
          rw [hL1]
      _ = g 0 * ∏ i ∈ Finset.range (L - 1), g (i + 1) := by rw [hg_L, mul_comm]
      _ = ∏ i ∈ Finset.range L, g i := by
          have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
          conv_rhs => rw [← hL1, Finset.prod_range_succ']
          rw [mul_comm]
  have hcoeff : ∀ n : ℕ, ∃ t : T, algebraMap T E t = G.coeff n := by
    intro n
    apply fixed_by_frob_mem_range (T := T) (E := E)
    calc
      (G.coeff n) ^ Fintype.card T = frob (G.coeff n) := by
        simp [frob]
      _ = (G.map frob.toRingHom).coeff n := (Polynomial.coeff_map frob.toRingHom n).symm
      _ = G.coeff n := by rw [hG_frob]
  let cT : ℕ → T := fun n ↦ Classical.choose (hcoeff n)
  let Fh : Polynomial T :=
    ∑ n ∈ Finset.range (G.natDegree + 1), Polynomial.C (cT n) * Polynomial.X ^ n
  have hFh_map : Fh.map (algebraMap T E) = G := by
    simp only [Fh, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    have hcongr :
        ∑ n ∈ Finset.range (G.natDegree + 1),
            Polynomial.C (algebraMap T E (cT n)) * Polynomial.X ^ n =
          ∑ n ∈ Finset.range (G.natDegree + 1), Polynomial.C (G.coeff n) * Polynomial.X ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Classical.choose_spec (hcoeff n)]
    rw [hcongr]
    exact G.as_sum_range_C_mul_X_pow.symm
  have hg_ne : ∀ i : ℕ, g i ≠ 0 := by
    intro i h0
    have hdi : (frob ^ i) δ ≠ 0 := (map_ne_zero (frob ^ i)).mpr hδ0
    have hdeg : (g i).natDegree = 2 := natDegree_C_add_C_mul_X_sq ((frob ^ i) h) hdi
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hG_deg : G.natDegree = 2 * L := by
    rw [Polynomial.natDegree_prod _ _ fun i _ ↦ hg_ne i]
    have hsum : ∑ i ∈ Finset.range L, (g i).natDegree = ∑ _i ∈ Finset.range L, 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact natDegree_C_add_C_mul_X_sq ((frob ^ i) h) ((map_ne_zero (frob ^ i)).mpr hδ0)
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hFh_deg : Fh.natDegree = 2 * L := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap T E).injective, hFh_map, hG_deg]
  have hFh_ne : Fh ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hFh_deg
    omega
  have hFh_lc : Fh.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hFh_ne
  refine ⟨Fh, hFh_deg, hFh_lc, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    let c : E := algebraMap T E Fh.leadingCoeff⁻¹
    let H' : Polynomial E := H.map (algebraMap T E)
    have hc0 : c ≠ 0 := (map_ne_zero (algebraMap T E)).mpr (inv_ne_zero hFh_lc)
    have hH' : Polynomial.C c * G = H' ^ 2 := by
      have hm := congrArg (Polynomial.map (algebraMap T E)) hH
      simpa only [Polynomial.map_mul, Polynomial.map_C, hFh_map, sq] using hm
    let β : E := -h / δ
    have hβ0 : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr hh) hδ0
    let Q₀ : Polynomial E := Polynomial.X ^ 2 - Polynomial.C β
    let Q : ℕ → Polynomial E := fun i ↦ Polynomial.X ^ 2 - Polynomial.C ((frob ^ i) β)
    have hg_fac : ∀ i : ℕ, g i = Polynomial.C ((frob ^ i) δ) * Q i := by
      intro i
      simp only [g, Q, mul_sub]
      have hmul : (frob ^ i) δ * (frob ^ i) β = -(frob ^ i) h := by
        rw [← map_mul, show δ * β = -h by simp [β, mul_div_cancel₀ _ hδ0], map_neg]
      rw [← Polynomial.C_mul, hmul, Polynomial.C_neg]
      abel
    have hG_fac :
        G = Polynomial.C (∏ i ∈ Finset.range L, (frob ^ i) δ) * ∏ i ∈ Finset.range L, Q i := by
      calc
        G = ∏ i ∈ Finset.range L, (Polynomial.C ((frob ^ i) δ) * Q i) :=
          Finset.prod_congr rfl fun i _ ↦ hg_fac i
        _ = (∏ i ∈ Finset.range L, Polynomial.C ((frob ^ i) δ)) * ∏ i ∈ Finset.range L, Q i :=
          Finset.prod_mul_distrib
        _ = Polynomial.C (∏ i ∈ Finset.range L, (frob ^ i) δ) * ∏ i ∈ Finset.range L, Q i := by
          rw [map_prod]
    let u : E := c * ∏ i ∈ Finset.range L, (frob ^ i) δ
    have hu0 : u ≠ 0 := by
      refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      exact (map_ne_zero (frob ^ i)).mpr hδ0
    have hu_eq : Polynomial.C u * ∏ i ∈ Finset.range L, Q i = H' ^ 2 := by
      rw [← hH', hG_fac, ← mul_assoc, ← Polynomial.C_mul]
    have hQ₀_ne : Q₀ ≠ 0 := (Polynomial.monic_X_pow_sub_C β (by decide)).ne_zero
    have hQ₀_deg : Q₀.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := β)
    have hQ₀_nu : ¬ IsUnit Q₀ :=
      Polynomial.not_isUnit_of_natDegree_pos Q₀ (by rw [hQ₀_deg]; decide)
    obtain ⟨P, hP_irred, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQ₀_nu hQ₀_ne
    have hP_prime : Prime P := hP_irred.prime
    have hQ₀_sqf : Squarefree Q₀ := (separable_X_sq_sub_C hcharE hβ0).squarefree
    have hP2_ndvd : ¬ P ^ 2 ∣ Q₀ := by
      intro hdvd
      rw [sq] at hdvd
      exact hP_irred.not_isUnit (hQ₀_sqf P hdvd)
    have hmult_u : emultiplicity P (Polynomial.C u) = 0 :=
      emultiplicity_of_isUnit_right hP_irred.not_isUnit
        (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu0))
    have hmult_Q :
        ∀ i : ℕ, emultiplicity P (Q i) = if (frob ^ i) β = β then (1 : ℕ∞) else 0 := by
      intro i
      split_ifs with hbi
      · have hQi : Q i = Q₀ := by simp only [Q, Q₀, hbi]
        rw [hQi]
        exact emultiplicity_eq_of_dvd_of_not_dvd (by simpa using hP_dvd) hP2_ndvd
      · refine emultiplicity_eq_zero.mpr fun hdvd ↦ hP_irred.not_isUnit ?_
        have hdiff : P ∣ Polynomial.C ((frob ^ i) β - β) := by
          have hsub : Q₀ - Q i = Polynomial.C ((frob ^ i) β - β) := by
            simp only [Q₀, Q, Polynomial.C_sub]
            abel
          rw [← hsub]
          exact dvd_sub hP_dvd hdvd
        have hcu : IsUnit (Polynomial.C ((frob ^ i) β - β)) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hbi))
        exact isUnit_of_dvd_unit hdiff hcu
    let S : Finset ℕ := (Finset.range L).filter (fun i ↦ (frob ^ i) β = β)
    have hmult_lhs :
        emultiplicity P (Polynomial.C u * ∏ i ∈ Finset.range L, Q i) = (S.card : ℕ∞) := by
      rw [emultiplicity_mul hP_prime, hmult_u, zero_add, Finset.emultiplicity_prod hP_prime]
      simp_rw [hmult_Q, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, S]
    have hmult_rhs : emultiplicity P (H' ^ 2) = 2 * emultiplicity P H' := by
      simpa using emultiplicity_pow hP_prime (a := H') (k := 2)
    have hmult_eq : (S.card : ℕ∞) = 2 * emultiplicity P H' := by
      rw [← hmult_lhs, ← hmult_rhs, hu_eq]
    have hS_dvd : S.card ∣ L := by
      let Stab : Subgroup (E ≃ₐ[T] E) :=
        { carrier := {σ | σ β = β}
          mul_mem' := fun {σ τ} hσ hτ ↦ by
            change (σ * τ) β = β
            rw [AlgEquiv.mul_apply, hτ, hσ]
          one_mem' := rfl
          inv_mem' := fun {σ} hσ ↦ by
            change σ⁻¹ β = β
            conv_lhs => rw [← hσ]
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
      have hdvd_card : Nat.card Stab ∣ Nat.card (E ≃ₐ[T] E) :=
        Subgroup.card_subgroup_dvd_card Stab
      rw [IsGalois.card_aut_eq_finrank T E] at hdvd_card
      have hcard_eq : S.card = Nat.card Stab := by
        let Sfin : Finset (Fin L) := Finset.univ.filter (fun i : Fin L ↦ (frob ^ i.1) β = β)
        have hS_fin : S.card = Sfin.card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
            (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h12 ↦ congrArg Fin.val h12) (fun ⟨j, hj⟩ hjm ↦ ?_)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
              (Finset.mem_filter.mp hjm).2⟩, rfl⟩
        have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow T E
        have hfin_stab : Sfin.card = Fintype.card Stab := by
          rw [Fintype.card_of_subtype (Finset.univ.filter (fun σ : E ≃ₐ[T] E ↦ σ β = β))
            (fun σ ↦ by simp [Stab]; rfl)]
          refine Finset.card_bij (fun i _ ↦ frob ^ i.1) (fun i hi ↦ ?_)
            (fun i₁ _ i₂ _ h12 ↦ hbij.1 h12) (fun σ hσ ↦ ?_)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · obtain ⟨i, hi⟩ := hbij.2 σ
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
            change (frob ^ i.1) β = β
            have hi' : frob ^ i.1 = σ := hi
            rw [hi']
            exact (Finset.mem_filter.mp hσ).2
        rw [hS_fin, hfin_stab, Nat.card_eq_fintype_card]
      rwa [hcard_eq]
    have hS_odd : Odd S.card := hodd.of_dvd_nat hS_dvd
    cases hm : emultiplicity P H' with
    | top =>
      rw [hm] at hmult_eq
      simp at hmult_eq
    | coe k =>
      rw [hm] at hmult_eq
      have hcard_even : S.card = 2 * k := by
        exact_mod_cast hmult_eq
      rcases hS_odd with ⟨m, hm⟩
      omega
  · intro s
    apply (algebraMap T E).injective
    have heval : algebraMap T E (Fh.eval s) = G.eval (algebraMap T E s) := by
      rw [← hFh_map, Polynomial.eval_map_apply]
    rw [heval, algebraMap_norm_eq_prod_frob]
    simp only [G, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, map_add, map_mul, map_pow, AlgEquiv.commutes]
    rfl

/-- Surjectivity of the subfield quadratic map `(x, s) ↦ x ^ 2 - δ * s ^ 2` over an odd-degree
extension `E / T` of finite fields of odd characteristic satisfying `(2 * [E : T] - 1) ^ 2 < |T|`,
proved via Weil's bound for quadratic character sums. -/
theorem subfieldQuadraticMap_surjective {T E : Type*} [Field T] [Finite T] [Field E] [Finite E]
    [Algebra T E] (hchar : ringChar T ≠ 2) (hodd : Odd (Module.finrank T E))
    (hcard : (2 * Module.finrank T E - 1) ^ 2 < Nat.card T) {δ : E} (hδ : ¬ IsSquare δ) :
    Function.Surjective (subfieldQuadraticMap T E δ) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have : Fintype E := Fintype.ofFinite E
  intro h
  by_cases hh : h = 0
  · subst hh
    exact ⟨0, (subfieldQuadraticMap T E δ).map_zero⟩
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact hδ ⟨0, by simp⟩
  obtain ⟨Fh, hFh_deg, _, hFh_nsq, hFh_eval⟩ :=
    norm_poly_not_isSquare (T := T) (E := E) hchar hodd hh hδ0
  have hL_pos : 1 ≤ Module.finrank T E := Module.finrank_pos
  have hFh_deg1 : 1 ≤ Fh.natDegree := by omega
  have hweil := PaperLib.Polynomial.abs_sum_quadraticChar_eval_le hchar hFh_deg1 hFh_nsq
  have hsum_eq :
      (∑ s : T, quadraticChar E (h + δ * algebraMap T E s ^ 2)) =
        ∑ s : T, quadraticChar T (Fh.eval s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hFh_eval s, quadraticChar_eq_quadraticChar_norm hchar]
  have hex_sq : ∃ s : T, IsSquare (h + δ * algebraMap T E s ^ 2) := by
    by_contra hno
    push Not at hno
    have hsum_int : ∑ s : T, quadraticChar T (Fh.eval s) = -(Nat.card T : ℤ) := by
      rw [← hsum_eq]
      have hterm : ∀ s : T, quadraticChar E (h + δ * algebraMap T E s ^ 2) = -1 :=
        fun s ↦ quadraticChar_neg_one_iff_not_isSquare.mpr (hno s)
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one,
        Nat.card_eq_fintype_card]
    have hsum_neg : (∑ s : T, quadraticChar T (Fh.eval s) : ℝ) = -(Nat.card T : ℝ) := by
      exact_mod_cast hsum_int
    rw [hsum_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), hFh_deg] at hweil
    have hcard_pos : (0 : ℝ) < Nat.card T := Nat.cast_pos.mpr Nat.card_pos
    have h2L1 : (0 : ℝ) < (2 * Module.finrank T E - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < 2 * Module.finrank T E - 1)
    have hcast_deg : ((2 * Module.finrank T E : ℕ) : ℝ) - 1 =
        ((2 * Module.finrank T E - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ 2 * Module.finrank T E := by omega
      rw [Nat.cast_sub h1]
      norm_num
    rw [hcast_deg] at hweil
    have hsq :
        (Nat.card T : ℝ) ^ 2 ≤
          (((2 * Module.finrank T E - 1 : ℕ) : ℝ) * Real.sqrt (Nat.card T)) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hle_real : (Nat.card T : ℝ) ≤ ((2 * Module.finrank T E - 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hle_nat : Nat.card T ≤ (2 * Module.finrank T E - 1) ^ 2 := by
      exact_mod_cast hle_real
    omega
  rcases hex_sq with ⟨s, x, hx⟩
  refine ⟨(x, s), ?_⟩
  simp only [subfieldQuadraticMap_apply]
  rw [← sq] at hx
  rw [← hx]
  ring

/-- The graph of the subfield quadratic map `(x, s) ↦ x ^ 2 - δ * s ^ 2` over an odd-degree
extension `E / T` of finite fields of odd characteristic satisfying `(2 * [E : T] - 1) ^ 2 < |T|`
is endpoint-midpoint complete. -/
theorem endpointMidpointComplete_subfieldQuadraticGraph {T E : Type*} [Field T] [Finite T]
    [Field E] [Finite E] [Algebra T E] (hchar : ringChar T ≠ 2)
    (hodd : Odd (Module.finrank T E))
    (hcard : (2 * Module.finrank T E - 1) ^ 2 < Nat.card T)
    {δ : E} (hδ : ¬ IsSquare δ) :
    EndpointMidpointComplete (quadraticGraph (subfieldQuadraticMap T E δ)) :=
  endpointMidpointComplete_quadraticGraph hchar (subfieldQuadraticMap T E δ)
    (subfieldQuadraticMap_anisotropic hδ)
    (subfieldQuadraticMap_surjective hchar hodd hcard hδ)

/-- **Subfield quadratic graph construction**: for every odd prime `p`, odd integer `L ≥ 1`, and
`k ≥ 1` with `(2 * L - 1) ^ 2 < p ^ k`, the vector space `Fin (k * (2 * L + 1)) → ZMod p` contains
an endpoint-midpoint complete `3`-AP-free subset of cardinality `p ^ (k * (L + 1))`. -/
theorem exists_endpointMidpointComplete_fin_vec (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (L k : ℕ) (hL_pos : 1 ≤ L) (hL_odd : Odd L) (hk_pos : 1 ≤ k)
    (hpk : (2 * L - 1) ^ 2 < p ^ k) :
    ∃ A : Finset (Fin (k * (2 * L + 1)) → ZMod p),
      EndpointMidpointComplete (A : Set (Fin (k * (2 * L + 1)) → ZMod p)) ∧
        A.card = p ^ (k * (L + 1)) := by
  classical
  have : NeZero L := ⟨by omega⟩
  let T : Type := GaloisField p k
  let E : Type := FiniteField.Extension T p L
  have : Fintype T := Fintype.ofFinite T
  have : Fintype E := Fintype.ofFinite E
  have hcharT : ringChar T ≠ 2 := (ringChar.eq T p).symm ▸ hp
  have hcharE : ringChar E ≠ 2 := (ringChar_eq_of_algebra (T := T) (E := E)).symm ▸ hcharT
  obtain ⟨δ, hδ⟩ := FiniteField.exists_nonsquare hcharE
  have hfin_TE : Module.finrank T E = L := FiniteField.finrank_extension T p L
  have hodd_TE : Odd (Module.finrank T E) := hfin_TE.symm ▸ hL_odd
  have hcard_T : Nat.card T = p ^ k := GaloisField.card p (n := k) (by omega)
  have hcard_cond : (2 * Module.finrank T E - 1) ^ 2 < Nat.card T := by rwa [hfin_TE, hcard_T]
  let Q : QuadraticMap T (E × T) E := subfieldQuadraticMap T E δ
  have hgraph : EndpointMidpointComplete (quadraticGraph Q) :=
    endpointMidpointComplete_subfieldQuadraticGraph hcharT hodd_TE hcard_cond hδ
  have hfin_T_zmod : Module.finrank (ZMod p) T = k := GaloisField.finrank p (by omega)
  have hfin_E_zmod : Module.finrank (ZMod p) E = k * L := by
    rw [FiniteField.finrank_zmod_extension T p L, hfin_T_zmod]
  have hfin_dom :
      Module.finrank (ZMod p) ((E × T) × E) =
        Module.finrank (ZMod p) (Fin (k * (2 * L + 1)) → ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_prod, hfin_E_zmod, hfin_T_zmod,
      Module.finrank_fin_fun]
    ring
  let e : ((E × T) × E) ≃ₗ[ZMod p] (Fin (k * (2 * L + 1)) → ZMod p) :=
    LinearEquiv.ofFinrankEq ((E × T) × E) (Fin (k * (2 * L + 1)) → ZMod p) hfin_dom
  let A₀ : Finset ((E × T) × E) := Finset.univ.image fun u : E × T ↦ (u, Q u)
  have hA₀_coe : (A₀ : Set ((E × T) × E)) = quadraticGraph Q := by ext ⟨u, y⟩; simp [A₀, eq_comm]
  have hA₀_card : A₀.card = p ^ (k * (L + 1)) := by
    have hinj : Function.Injective (fun u : E × T ↦ (u, Q u)) :=
      fun _ _ hEq ↦ congrArg Prod.fst hEq
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      FiniteField.natCard_extension T p L, hcard_T, ← pow_mul, ← pow_add, mul_add, mul_one]
  let A : Finset (Fin (k * (2 * L + 1)) → ZMod p) := A₀.map e.toEquiv.toEmbedding
  refine ⟨A, ?_, by rw [Finset.card_map, hA₀_card]⟩
  have hA_coe :
      (A : Set (Fin (k * (2 * L + 1)) → ZMod p)) = e.toAddEquiv '' (A₀ : Set ((E × T) × E)) := by
    ext v; simp [A]
  rwa [hA_coe, EndpointMidpointComplete.image_addEquiv, hA₀_coe]

end Papers.arxiv_2606_30186
