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

public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.GraphMetrics
public import Papers.arxiv_2601_10845.DomainConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Complement Diameter Bounds for $n$-Total Graphs over Prime-Ideal Unions

Formalization of the Section 1 single-prime disjointness property and Corollary 2.25 of
M. AbiHabib and A. Badawi, *The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`),
giving the lower bound `m - 2 ≤ diam(n-TG(R \ D))` unconditionally across all finite products
of integral domains and finite families of pairwise incomparable prime ideals.

## Main declarations

* `Papers.arxiv_2601_10845.nTotalGraph_not_adj_of_isPrime`: no edge of `n-TG(R)` crosses
  between a single prime ideal `I` and its complement `R \ I`.
* `Papers.arxiv_2601_10845.two_le_ediam_of_prod_isDomain_idealUnion`: in a finite nonempty
  product of integral domains with `D` a finite union of prime ideals and `1 ≤ n`, any finite
  extended diameter `m` of `n-TG(R)` satisfies `2 ≤ m`.
* `Papers.arxiv_2601_10845.sub_two_le_ediam_induce_compl_of_ediam_eq`: if `n-TG(R)` has finite
  extended diameter `m`, then the induced subgraph on `R \ D` has extended diameter at least
  `m - 2`.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section SinglePrimeDisjointness

/-- For a single prime ideal `I` of a commutative ring `R` and `1 ≤ n`, no edge of `n-TG(R)`
connects a vertex in `I` to a vertex outside `I`. -/
theorem nTotalGraph_not_adj_of_isPrime {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsPrime)
    {n : ℕ} (hn : 1 ≤ n) {x y : R} (hx : x ∈ I) (hy : y ∉ I) :
    ¬ (nTotalGraph R (I : Set R) n).Adj x y := by
  intro hadj
  rw [nTotalGraph_adj] at hadj
  have hyn : y ^ n ∈ I := by
    simpa using I.sub_mem hadj.2 (Ideal.pow_mem_of_mem I hx n hn)
  exact hy (hI.mem_of_pow_mem n hyn)

end SinglePrimeDisjointness

section ProductComplementDiameter

private lemma edist_zero_le_one_of_mem_idealUnion {S : Type*} [CommRing S] {ι : Type*}
    (P : ι → Ideal S) {n : ℕ} (hn : 1 ≤ n) {u : S} (hu : u ∈ ⋃ j, (P j : Set S)) :
    (nTotalGraph S (⋃ j, (P j : Set S)) n).edist 0 u ≤ 1 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hadj : (nTotalGraph S (⋃ j, (P j : Set S)) n).Adj 0 u := by
      rw [nTotalGraph_adj, zero_pow (by omega : n ≠ 0), zero_add]
      refine ⟨Ne.symm hu0, ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨j, Ideal.pow_mem_of_mem (P j) hj n hn⟩
    exact (edist_eq_one_iff_adj.mpr hadj).le

private lemma add_mem_compl_idealUnion {S : Type*} [CommRing S] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (P : Fin ℓ → Ideal S) {p₀ q : S} (hp₀ : p₀ ∈ P ⟨0, by omega⟩)
    (hp₀_other : ∀ j ≠ ⟨0, by omega⟩, p₀ ∉ P j)
    (hq : ∀ j ≠ ⟨0, by omega⟩, q ∈ P j) (hq₀ : q ∉ P ⟨0, by omega⟩) :
    p₀ + q ∈ (⋃ j, (P j : Set S))ᶜ := by
  intro hwD
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwD
  by_cases hj0 : j = ⟨0, by omega⟩
  · have hmem : (p₀ + q) - p₀ ∈ P ⟨0, by omega⟩ := (P _).sub_mem (hj0 ▸ hj) hp₀
    exact hq₀ (by convert hmem using 1; ring)
  · have hmem : (p₀ + q) - q ∈ P j := (P j).sub_mem hj (hq j hj0)
    exact hp₀_other j hj0 (by convert hmem using 1; ring)

private lemma two_le_of_ediam_eq_coe {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime) {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (hdiam : (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).ediam = m) :
    2 ≤ ℓ := by
  let S := Π i : Fin k, R i
  let i₀ : Fin k := ⟨0, by omega⟩
  have hconn : (nTotalGraph S (⋃ j, (P j : Set S)) n).Connected :=
    (nTotalGraph S (⋃ j, (P j : Set S)) n).connected_of_ediam_ne_top
      (by rw [hdiam]; exact ENat.natCast_ne_top m)
  obtain ⟨m', x, hxD, hxsum⟩ := idealUnion_sum_one_of_connected P hn hconn
  by_contra! hlt
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
  · by_cases hm' : m' = 0
    · subst hm'
      exact zero_ne_one (congrFun (by simpa using hxsum : (0 : S) = 1) i₀)
    · have hmem := hxD ⟨0, Nat.pos_of_ne_zero hm'⟩
      simp at hmem
  · have hmem_all : ∀ r, x r ∈ P ⟨0, by omega⟩ := fun r ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hxD r)
      obtain rfl : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact hj
    have h1 : (1 : S) ∈ P ⟨0, by omega⟩ := hxsum ▸ Submodule.sum_mem _ fun r _ ↦ hmem_all r
    exact (hP ⟨0, by omega⟩).ne_top ((Ideal.eq_top_iff_one (P ⟨0, by omega⟩)).mpr h1)

/-- In a nonempty finite product of integral domains, if `D` is a finite union of prime ideals,
`1 ≤ n`, and `n-TG(R)` has finite extended diameter `m`, then `2 ≤ m`. In particular, `m - 2`
never truncates in `ℕ`. -/
theorem two_le_ediam_of_prod_isDomain_idealUnion {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime) {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (hdiam : (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).ediam = m) :
    2 ≤ m := by
  let S := Π i : Fin k, R i
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  have h01 : (0 : S) ≠ 1 := fun h ↦ zero_ne_one (congrFun h ⟨0, by omega⟩)
  have hnot_adj : ¬ G.Adj 0 1 := by
    intro hadj
    rw [nTotalGraph_adj, zero_pow (by omega : n ≠ 0), one_pow, zero_add] at hadj
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hadj.2
    exact (hP j).ne_top ((P j).eq_top_iff_one.mpr hj)
  have h2 : (2 : ℕ∞) ≤ G.edist 0 1 := by
    by_contra! hlt
    rw [show (2 : ℕ∞) = 1 + 1 from rfl] at hlt
    have hle1 : G.edist 0 1 ≤ 1 := Order.le_of_lt_add_one hlt
    rw [edist_le_one_iff_adj_or_eq] at hle1
    exact hle1.elim hnot_adj h01
  have hle : (2 : ℕ∞) ≤ m := hdiam ▸ h2.trans edist_le_ediam
  exact_mod_cast hle

private lemma edist_zero_le_two_of_adj_add {S : Type*} [CommRing S] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (P : Fin ℓ → Ideal S) {n : ℕ} (hn : 1 ≤ n)
    {p₀ q v : S} (hp₀ : p₀ ∈ P ⟨0, by omega⟩)
    (hq : ∀ j : Fin ℓ, j ≠ ⟨0, by omega⟩ → q ∈ P j)
    (hv : v ∈ (⋃ j, (P j : Set S))ᶜ)
    (hadj : (nTotalGraph S (⋃ j, (P j : Set S)) n).Adj (p₀ + q) v) :
    (nTotalGraph S (⋃ j, (P j : Set S)) n).edist 0 v ≤ 2 := by
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  rw [nTotalGraph_adj] at hadj
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hadj.2
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (p₀ + q) q n
    have hpow : (p₀ + q) ^ n - q ^ n ∈ P ⟨0, by omega⟩ :=
      hc ▸ (P _).mul_mem_right c (by simpa using hp₀)
    have hqv : q ^ n + v ^ n ∈ P ⟨0, by omega⟩ :=
      (by ring : q ^ n + v ^ n = ((p₀ + q) ^ n + v ^ n) - ((p₀ + q) ^ n - q ^ n)) ▸
        (P _).sub_mem hj hpow
    have hqD : q ∈ D := Set.mem_iUnion.mpr
      ⟨⟨1, by omega⟩, hq ⟨1, by omega⟩ (by simp [Fin.ext_iff])⟩
    have hadjqv : G.Adj q v := (nTotalGraph_adj (R := S) (D := D) (n := n)).mpr
      ⟨fun h ↦ hv (h ▸ hqD), Set.mem_iUnion.mpr ⟨_, hqv⟩⟩
    exact G.edist_triangle.trans (add_le_add (edist_zero_le_one_of_mem_idealUnion P hn hqD)
      (edist_eq_one_iff_adj.mpr hadjqv).le)
  · obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (p₀ + q) p₀ n
    have hpow : (p₀ + q) ^ n - p₀ ^ n ∈ P j :=
      hc ▸ (P j).mul_mem_right c (by simpa using hq j hj0)
    have hpv : p₀ ^ n + v ^ n ∈ P j :=
      (by ring : p₀ ^ n + v ^ n = ((p₀ + q) ^ n + v ^ n) - ((p₀ + q) ^ n - p₀ ^ n)) ▸
        (P j).sub_mem hj hpow
    have hpD : p₀ ∈ D := Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hp₀⟩
    have hadjpv : G.Adj p₀ v := (nTotalGraph_adj (R := S) (D := D) (n := n)).mpr
      ⟨fun h ↦ hv (h ▸ hpD), Set.mem_iUnion.mpr ⟨j, hpv⟩⟩
    exact G.edist_triangle.trans (add_le_add (edist_zero_le_one_of_mem_idealUnion P hn hpD)
      (edist_eq_one_iff_adj.mpr hadjpv).le)

private lemma exists_coord_support_of_iInter_eq_bot {k : ℕ} (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j))
    (hbot : ∀ r : Π i, R i, (∀ j, r ∈ P j) → r = 0) :
    ∃ s₀ : Fin k, (∀ x : Π i, R i, x ∈ P ⟨0, by omega⟩ ↔ x s₀ = 0) ∧
      (∀ j : Fin ℓ, j ≠ ⟨0, by omega⟩ → (fun i ↦ if i = s₀ then (1 : R i) else 0) ∈ P j) := by
  classical
  let S := Π i : Fin k, R i
  let e : Fin k → S := fun s i ↦ if i = s then 1 else 0
  have he_sum : ∑ s : Fin k, e s = 1 := by
    ext i; rw [Finset.sum_apply, Pi.one_apply]; simp [e]
  have he_mul : ∀ s t : Fin k, s ≠ t → e s * e t = 0 := by
    intro s t hst
    ext i; rw [Pi.mul_apply, Pi.zero_apply]
    by_cases his : i = s
    · subst his; simp [e, hst]
    · simp [e, his]
  have hcoord : ∀ j : Fin ℓ, ∃ s : Fin k, e s ∉ P j ∧ ∀ t, t ≠ s → e t ∈ P j := by
    intro j
    have hex : ∃ s : Fin k, e s ∉ P j := by
      by_contra! hmem
      exact (hP j).ne_top ((P j).eq_top_iff_one.mpr
        (he_sum ▸ Submodule.sum_mem _ fun s _ ↦ hmem s))
    obtain ⟨s, hs⟩ := hex
    refine ⟨s, hs, fun t hts ↦ ?_⟩
    exact ((hP j).mem_or_mem (he_mul s t hts.symm ▸ (P j).zero_mem)).resolve_left hs
  choose coord hcoord_not hcoord_other using hcoord
  have hzero_mem : ∀ (j : Fin ℓ) (x : S), x (coord j) = 0 → x ∈ P j := by
    intro j x hx0
    have h1sub : 1 - e (coord j) ∈ P j := by
      have heq : (1 : S) - e (coord j) = ∑ t ∈ Finset.univ.erase (coord j), e t := by
        rw [← he_sum, ← Finset.add_sum_erase Finset.univ e (Finset.mem_univ (coord j))]
        ring
      exact heq ▸ Submodule.sum_mem _ fun t ht ↦ hcoord_other j t (Finset.ne_of_mem_erase ht)
    have hxe : x = x * (1 - e (coord j)) := by
      ext i; rw [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      by_cases hi : i = coord j
      · subst hi; simp [e, hx0]
      · simp [e, hi]
    exact hxe ▸ (P j).mul_mem_left x h1sub
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let s₀ : Fin k := coord j₀
  let J : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ coord j = s₀
  have hJ_sub : ∀ j ∈ J, j = j₀ := by
    by_contra! hne
    obtain ⟨j₁, hj₁_mem, hj₁_ne⟩ := hne
    have hj₀_mem : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩
    have hpick : ∀ j ∈ J, ∃ x : S, x ∈ P j ∧ x s₀ ≠ 0 := by
      intro j _
      have hex_other : ∃ j' ∈ J, j' ≠ j :=
        if hjj₀ : j = j₀ then ⟨j₁, hj₁_mem, hjj₀ ▸ hj₁_ne⟩ else ⟨j₀, hj₀_mem, Ne.symm hjj₀⟩
      obtain ⟨j', hj'_mem, hj'_ne⟩ := hex_other
      have hs'_eq : coord j' = s₀ := (Finset.mem_filter.mp hj'_mem).2
      have hnotle : ¬ P j ≤ P j' := hincomp hj'_ne.symm
      rw [IsConcreteLE.not_le_iff_exists] at hnotle
      obtain ⟨x, hxP, hxnot⟩ := hnotle
      exact ⟨x, hxP, fun hx0 ↦ hxnot (hzero_mem j' x (hs'_eq.symm ▸ hx0))⟩
    choose x hxP hx_ne using hpick
    let y : Fin ℓ → S := fun j ↦ if hj : j ∈ J then x j hj else 1
    let r₀ : S := (∏ j ∈ J, y j) * e s₀
    have hr₀_mem : ∀ r : Fin ℓ, r₀ ∈ P r := fun r ↦ by
      by_cases hr : r ∈ J
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem y hr
        exact (by dsimp only [r₀]; rw [hq]; ring : r₀ = y r * (q * e s₀)) ▸
          (P r).mul_mem_right _ (by simp [y, hr, hxP r hr])
      · have hcr : s₀ ≠ coord r := fun h ↦
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h.symm⟩)
        exact (P r).mul_mem_left _ (hcoord_other r s₀ hcr)
    have hr₀_s0 : ((∏ j ∈ J, y j) * e s₀) s₀ = 0 := congrFun (hbot r₀ hr₀_mem) s₀
    rw [Pi.mul_apply, Finset.prod_apply] at hr₀_s0
    simp only [e, ite_true, mul_one] at hr₀_s0
    rw [Finset.prod_eq_zero_iff] at hr₀_s0
    obtain ⟨j, hjJ, hj0⟩ := hr₀_s0
    exact hx_ne j hjJ ((by simp [y, hjJ] : y j s₀ = x j hjJ s₀) ▸ hj0)
  have hj_ne : ∀ j : Fin ℓ, j ≠ j₀ → e s₀ ∈ P j := fun j hj ↦
    hcoord_other j s₀ fun h ↦ hj (hJ_sub j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩))
  refine ⟨s₀, fun x ↦ ⟨fun hx ↦ ?_, fun hx0 ↦ hzero_mem j₀ x hx0⟩, hj_ne⟩
  have hxe_mem : ∀ j : Fin ℓ, x * e s₀ ∈ P j := fun j ↦
    if hj : j = j₀ then hj ▸ (P j₀).mul_mem_right (e s₀) hx
    else (P j).mul_mem_left x (hj_ne j hj)
  have h0 := congrFun (hbot (x * e s₀) hxe_mem) s₀
  rw [Pi.mul_apply] at h0
  simpa [e] using h0

private lemma ediam_le_two_of_compl_ediam_zero {k : ℕ} (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : 1 ≤ n)
    (hH0 : ((nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).induce
      (⋃ j, (P j : Set (Π i, R i)))ᶜ).ediam = 0) :
    (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).ediam ≤ 2 := by
  classical
  let S := Π i : Fin k, R i
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  have hsub : Subsingleton ↑Dᶜ := ediam_eq_zero_iff_subsingleton.mp hH0
  have h1Dc : (1 : S) ∈ Dᶜ := fun h1D ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h1D
    exact (hP j).ne_top ((P j).eq_top_iff_one.mpr hj)
  have hDc_eq_one : ∀ v ∈ Dᶜ, v = 1 := fun v hv ↦ congrArg Subtype.val
    (@Subsingleton.elim ↑Dᶜ hsub ⟨v, hv⟩ ⟨1, h1Dc⟩)
  have hpow_ne_zero : ∀ u : S, u ≠ 0 → u ^ n ≠ 0 := fun u hu0 hpow ↦ hu0 <| by
    ext i; exact (pow_eq_zero_iff (by omega : n ≠ 0)).mp (congrFun hpow i)
  have hadj_one : ∀ u ∈ D, u ≠ 0 → G.Adj u 1 := by
    intro u huD hu0
    have hsum_ne_one : u ^ n + 1 ^ n ≠ 1 := fun heq ↦
      hpow_ne_zero u hu0 (by simpa [one_pow] using heq)
    have hsumD : u ^ n + 1 ^ n ∈ D := by
      by_contra hnot
      exact hsum_ne_one (hDc_eq_one _ hnot)
    exact (nTotalGraph_adj (R := S) (D := D) (n := n)).mpr ⟨fun h ↦ h1Dc (h ▸ huD), hsumD⟩
  have hP0_ne_bot : ∃ u₀ ∈ P ⟨0, by omega⟩, u₀ ≠ 0 := by
    have hnotle : ¬ P ⟨0, by omega⟩ ≤ P ⟨1, by omega⟩ := hincomp (by simp [Fin.ext_iff])
    rw [IsConcreteLE.not_le_iff_exists] at hnotle
    obtain ⟨u₀, hu₀, hu₀not⟩ := hnotle
    exact ⟨u₀, hu₀, fun h ↦ hu₀not (h ▸ (P _).zero_mem)⟩
  obtain ⟨u₀, hu₀P, hu₀_ne⟩ := hP0_ne_bot
  have hu₀D : u₀ ∈ D := Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hu₀P⟩
  have h01_le : G.edist 0 1 ≤ 2 := G.edist_triangle.trans
    (add_le_add (edist_zero_le_one_of_mem_idealUnion P hn hu₀D)
      (edist_eq_one_iff_adj.mpr (hadj_one u₀ hu₀D hu₀_ne)).le)
  have hD1_le : ∀ x ∈ D, G.edist x 1 ≤ 2 := fun x hx ↦
    if hx0 : x = 0 then hx0 ▸ h01_le
    else (edist_eq_one_iff_adj.mpr (hadj_one x hx hx0)).le.trans (by decide)
  refine ediam_le_of_edist_le fun x y ↦ ?_
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · exact G.edist_triangle.trans
      (add_le_add (edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn hx)
        (edist_zero_le_one_of_mem_idealUnion P hn hy))
  · rw [hDc_eq_one y hy]; exact hD1_le x hx
  · rw [hDc_eq_one x hx, edist_comm]; exact hD1_le y hy
  · rw [hDc_eq_one x hx, hDc_eq_one y hy]; simp

private lemma edist_zero_w_le_two_of_compl_eq_top {k : ℕ} (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : 1 ≤ n)
    {p₀ q : Π i, R i} (hp₀ : p₀ ∈ P ⟨0, by omega⟩) (hp₀_other : ∀ j ≠ ⟨0, by omega⟩, p₀ ∉ P j)
    (hq : ∀ j ≠ ⟨0, by omega⟩, q ∈ P j) (hq₀ : q ∉ P ⟨0, by omega⟩)
    (hHtop : (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).induce
      (⋃ j, (P j : Set (Π i, R i)))ᶜ = ⊤) :
    (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).edist 0 (p₀ + q) ≤ 2 := by
  classical
  let S := Π i : Fin k, R i
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  let w : S := p₀ + q
  have hwDc : w ∈ Dᶜ := add_mem_compl_idealUnion hℓ P hp₀ hp₀_other hq hq₀
  have hDc_adj : ∀ w' ∈ Dᶜ, w' ≠ w → G.Adj w' w := fun w' hw' hne ↦ by
    have hsub : (G.induce Dᶜ).Adj ⟨w', hw'⟩ ⟨w, hwDc⟩ := by
      rw [hHtop, top_adj]; exact fun h ↦ hne (congrArg Subtype.val h)
    exact hsub
  by_cases hinter : ∃ r₀ : S, (∀ j, r₀ ∈ P j) ∧ r₀ ≠ 0
  · obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ := hinter
    have hw'Dc : w + r₀ ∈ Dᶜ := fun hmem ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact hwDc (Set.mem_iUnion.mpr ⟨j, by simpa using (P j).sub_mem hj (hr₀_mem j)⟩)
    exact edist_zero_le_two_of_adj_add hℓ P hn ((P _).add_mem hp₀ (hr₀_mem _)) hq hwDc
      ((by dsimp only [w]; ring : (p₀ + r₀) + q = w + r₀) ▸
        hDc_adj (w + r₀) hw'Dc fun h ↦ hr₀_ne (add_eq_left.mp h))
  · push Not at hinter
    obtain ⟨s₀, hs₀_iff, hs₀_other⟩ :=
      exists_coord_support_of_iInter_eq_bot R hℓ P hP hincomp hinter
    have hqs₀ : q s₀ ≠ 0 := fun h ↦ hq₀ ((hs₀_iff q).mpr h)
    by_cases hc : ∃ c : R s₀, c ≠ 0 ∧ c ≠ 1
    · obtain ⟨c, hc0, hc1⟩ := hc
      let e₀ : S := fun i ↦ if i = s₀ then 1 else 0
      let q' : S := Function.update q s₀ (c * q s₀)
      let m₀ : S := Function.update (1 : S) s₀ ((c - 1) * q s₀)
      have hq'diff : ∀ j ≠ ⟨0, by omega⟩, q' - q ∈ P j := fun j hj ↦ by
        have heq : q' - q = m₀ * e₀ := by
          ext i; rw [Pi.sub_apply, Pi.mul_apply]
          by_cases hi : i = s₀
          · subst hi; simp [q', m₀, e₀]; ring
          · simp [q', m₀, e₀, hi]
        exact heq ▸ (P j).mul_mem_left _ (hs₀_other j hj)
      have hq' : ∀ j ≠ ⟨0, by omega⟩, q' ∈ P j := fun j hj ↦
        (by ring : q' = q + (q' - q)) ▸ (P j).add_mem (hq j hj) (hq'diff j hj)
      let w' : S := p₀ + q'
      have hp₀s0 : p₀ s₀ = 0 := (hs₀_iff p₀).mp hp₀
      have hw'Dc : w' ∈ Dᶜ := fun hw'D ↦ by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw'D
        by_cases hj0 : j = ⟨0, by omega⟩
        · have hw's0 : (p₀ + q') s₀ = 0 := (hs₀_iff w').mp (hj0 ▸ hj)
          rw [Pi.add_apply, hp₀s0, zero_add] at hw's0
          simp only [q', Function.update_self] at hw's0
          exact (mul_ne_zero hc0 hqs₀) hw's0
        · have hdiff : w' - w ∈ P j :=
            (by dsimp only [w', w]; ring : w' - w = q' - q) ▸ hq'diff j hj0
          exact hwDc (Set.mem_iUnion.mpr ⟨j, by simpa using (P j).sub_mem hj hdiff⟩)
      have hne : w' ≠ w := fun heq ↦ by
        have hs0 : (p₀ + q') s₀ = (p₀ + q) s₀ := congrFun heq s₀
        rw [Pi.add_apply, Pi.add_apply, hp₀s0, zero_add, zero_add] at hs0
        simp only [q', Function.update_self] at hs0
        have hmul : (c - 1) * q s₀ = 0 := by
          calc
            (c - 1) * q s₀ = c * q s₀ - q s₀ := by ring
            _ = 0 := sub_eq_zero.mpr hs0
        exact (mul_ne_zero (sub_ne_zero.mpr hc1) hqs₀) hmul
      exact edist_zero_le_two_of_adj_add hℓ P hn hp₀ hq' hwDc (hDc_adj w' hw'Dc hne)
    · push Not at hc
      have hqs0_one : q s₀ = 1 := hc (q s₀) hqs₀
      have hneg1 : (-1 : R s₀) = 1 := hc (-1) (neg_ne_zero.mpr one_ne_zero)
      have h2_zero : (1 : R s₀) + 1 = 0 := by
        nth_rw 1 [← hneg1]
        exact neg_add_cancel 1
      have hp₀s0 : p₀ s₀ = 0 := (hs₀_iff p₀).mp hp₀
      have hws0 : w s₀ = 1 := by simp [w, hp₀s0, hqs0_one]
      have hqw_mem : q ^ n + w ^ n ∈ P ⟨0, by omega⟩ := by
        rw [hs₀_iff, Pi.add_apply, Pi.pow_apply, Pi.pow_apply, hqs0_one, hws0, one_pow]
        exact h2_zero
      have hqD : q ∈ D := Set.mem_iUnion.mpr
        ⟨⟨1, by omega⟩, hq ⟨1, by omega⟩ (by simp [Fin.ext_iff])⟩
      have hadjqw : G.Adj q w := (nTotalGraph_adj (R := S) (D := D) (n := n)).mpr
        ⟨fun h ↦ hwDc (h ▸ hqD), Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hqw_mem⟩⟩
      exact G.edist_triangle.trans (add_le_add (edist_zero_le_one_of_mem_idealUnion P hn hqD)
        (edist_eq_one_iff_adj.mpr hadjqw).le)

private lemma ediam_le_add_two_of_two_le_compl_ediam {S : Type*} [CommRing S] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (P : Fin ℓ → Ideal S) (hP : ∀ j, (P j).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : 1 ≤ n) {d₂ : ℕ}
    (hH : ((nTotalGraph S (⋃ j, (P j : Set S)) n).induce
      (⋃ j, (P j : Set S))ᶜ).ediam = ((d₂ + 2 : ℕ) : ℕ∞)) :
    (nTotalGraph S (⋃ j, (P j : Set S)) n).ediam ≤ ((d₂ + 2 + 2 : ℕ) : ℕ∞) := by
  classical
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  let H := G.induce Dᶜ
  have h1Dc : (1 : S) ∈ Dᶜ := fun h1D ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h1D
    exact (hP j).ne_top ((P j).eq_top_iff_one.mpr hj)
  obtain ⟨p₀, hp₀, hp₀_other⟩ :=
    exists_mem_notMem_iUnion_of_pairwise_incomparable P hP hincomp ⟨0, by omega⟩
  obtain ⟨q, hq, hq₀⟩ :=
    exists_mem_iInter_notMem_of_pairwise_incomparable P hP hincomp ⟨0, by omega⟩
  have hwDc : p₀ + q ∈ Dᶜ := add_mem_compl_idealUnion hℓ P hp₀ hp₀_other hq hq₀
  have hHconn : H.Connected :=
    @connected_of_ediam_ne_top _ H ⟨⟨1, h1Dc⟩⟩ (by rw [hH]; exact ENat.natCast_ne_top _)
  have hDc_le : ∀ a ∈ D, ∀ b ∈ Dᶜ, G.edist a b ≤ ((d₂ + 2 + 2 : ℕ) : ℕ∞) := by
    intro a ha b hb
    have ha0 : G.edist a 0 ≤ 1 := edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn ha
    by_cases hbw : b = p₀ + q
    · subst hbw
      have hntriv : Nontrivial ↑Dᶜ := nontrivial_of_ediam_ne_zero (by rw [hH]; simp)
      obtain ⟨z₀, hz₀⟩ := exists_ne (⟨p₀ + q, hwDc⟩ : ↑Dᶜ)
      obtain ⟨γ⟩ := hHconn ⟨p₀ + q, hwDc⟩ z₀
      cases γ with
      | nil => exact absurd rfl hz₀.symm
      | @cons _ z₁ _ hadj _ =>
        have h0z₁ : G.edist 0 z₁.1 ≤ 2 :=
          edist_zero_le_two_of_adj_add hℓ P hn hp₀ hq z₁.2 hadj
        have hz₁w : G.edist z₁.1 (p₀ + q) ≤ 1 :=
          ((edist_eq_one_iff_adj (G := G)).mpr hadj.symm).le
        have htri : G.edist 0 (p₀ + q) ≤ G.edist 0 z₁.1 + G.edist z₁.1 (p₀ + q) :=
          G.edist_triangle
        calc
          G.edist a (p₀ + q) ≤ G.edist a 0 + G.edist 0 (p₀ + q) := G.edist_triangle
          _ ≤ G.edist a 0 + (G.edist 0 z₁.1 + G.edist z₁.1 (p₀ + q)) := add_le_add le_rfl htri
          _ ≤ 1 + (2 + 1) := add_le_add ha0 (add_le_add h0z₁ hz₁w)
          _ = ((4 : ℕ) : ℕ∞) := by decide
          _ ≤ ((d₂ + 2 + 2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 4 ≤ d₂ + 2 + 2)
    · have hHdist : H.edist ⟨p₀ + q, hwDc⟩ ⟨b, hb⟩ ≤ ((d₂ + 2 : ℕ) : ℕ∞) :=
        hH ▸ edist_le_ediam
      obtain ⟨γ, hγlen⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hHdist)
      have hγ_le : γ.length ≤ d₂ + 2 := by rw [← hγlen] at hHdist; exact_mod_cast hHdist
      cases γ with
      | nil => exact absurd rfl hbw
      | @cons _ z₁ _ hadj γ' =>
        have hγ'_le : γ'.length ≤ d₂ + 1 := by simp at hγ_le; omega
        have h0z₁ : G.edist 0 z₁.1 ≤ 2 :=
          edist_zero_le_two_of_adj_add hℓ P hn hp₀ hq z₁.2 hadj
        have hz₁b : G.edist z₁.1 b ≤ ((d₂ + 1 : ℕ) : ℕ∞) := by
          have hmap := edist_le (γ'.map (Embedding.induce Dᶜ).toHom)
          rw [Walk.length_map] at hmap
          exact hmap.trans (by exact_mod_cast hγ'_le)
        have htri : G.edist 0 b ≤ G.edist 0 z₁.1 + G.edist z₁.1 b := G.edist_triangle
        calc
          G.edist a b ≤ G.edist a 0 + G.edist 0 b := G.edist_triangle
          _ ≤ G.edist a 0 + (G.edist 0 z₁.1 + G.edist z₁.1 b) := add_le_add le_rfl htri
          _ ≤ 1 + (2 + ((d₂ + 1 : ℕ) : ℕ∞)) := add_le_add ha0 (add_le_add h0z₁ hz₁b)
          _ = ((d₂ + 2 + 2 : ℕ) : ℕ∞) := by norm_cast; omega
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
  · calc
      G.edist u v ≤ G.edist u 0 + G.edist 0 v := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add
        (edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn hu)
        (edist_zero_le_one_of_mem_idealUnion P hn hv)
      _ ≤ ((d₂ + 2 + 2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ d₂ + 2 + 2)
  · exact hDc_le u hu v hv
  · rw [edist_comm]; exact hDc_le v hv u hu
  · have hle : H.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ ((d₂ + 2 : ℕ) : ℕ∞) := hH ▸ edist_le_ediam
    exact ((Embedding.induce Dᶜ).toHom.edist_le ⟨u, hu⟩ ⟨v, hv⟩).trans
      (hle.trans (by exact_mod_cast (by omega : d₂ + 2 ≤ d₂ + 2 + 2)))

/-- Unconditionally in a finite product of integral domains, if `D` is a union of prime ideals
that are pairwise incomparable and `n-TG(R)` has finite extended diameter `m`, then the induced
subgraph on `R \ D` has extended diameter at least `m - 2`. -/
theorem sub_two_le_ediam_induce_compl_of_ediam_eq {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {ℓ : ℕ} (P : Fin ℓ → Ideal (Π i, R i)) (hP : ∀ j, (P j).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (hdiam : (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).ediam = m) :
    ((m - 2 : ℕ) : ℕ∞) ≤
      ((nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).induce
        (⋃ j, (P j : Set (Π i, R i)))ᶜ).ediam := by
  classical
  let S := Π i : Fin k, R i
  let D : Set S := ⋃ j, (P j : Set S)
  let G := nTotalGraph S D n
  let H := G.induce Dᶜ
  have hℓ : 2 ≤ ℓ := two_le_of_ediam_eq_coe hk R P hP hn hdiam
  cases hH : H.ediam with
  | top => exact le_top
  | coe d₀ =>
    rcases d₀ with _ | _ | d₂
    · have hG_le : G.ediam ≤ 2 := ediam_le_two_of_compl_ediam_zero R hℓ P hP hincomp hn hH
      have hm_le : m ≤ 2 := by rw [hdiam] at hG_le; exact_mod_cast hG_le
      simp [Nat.sub_eq_zero_of_le hm_le]
    · obtain ⟨p₀, hp₀, hp₀_other⟩ :=
        exists_mem_notMem_iUnion_of_pairwise_incomparable P hP hincomp ⟨0, by omega⟩
      obtain ⟨q, hq, hq₀⟩ :=
        exists_mem_iInter_notMem_of_pairwise_incomparable P hP hincomp ⟨0, by omega⟩
      have hntriv : Nontrivial ↑Dᶜ := nontrivial_of_ediam_ne_zero (by rw [hH]; simp)
      have hHtop : H = ⊤ := ediam_eq_one.mp hH
      have hwDc : p₀ + q ∈ Dᶜ := add_mem_compl_idealUnion hℓ P hp₀ hp₀_other hq hq₀
      have h0v_le : ∀ v ∈ Dᶜ, G.edist 0 v ≤ 2 := fun v hv ↦
        if hvw : v = p₀ + q then
          hvw ▸ edist_zero_w_le_two_of_compl_eq_top R hℓ P hP hincomp hn
            hp₀ hp₀_other hq hq₀ hHtop
        else
          have hadj : G.Adj (p₀ + q) v := by
            have hsub : H.Adj ⟨p₀ + q, hwDc⟩ ⟨v, hv⟩ := by
              rw [hHtop, top_adj]; exact fun h ↦ hvw (congrArg Subtype.val h).symm
            exact hsub
          edist_zero_le_two_of_adj_add hℓ P hn hp₀ hq hv hadj
      have hG_le : G.ediam ≤ 3 := by
        refine ediam_le_of_edist_le fun x y ↦ ?_
        by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
        · exact G.edist_triangle.trans (add_le_add
            (edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn hx)
            (edist_zero_le_one_of_mem_idealUnion P hn hy) |>.trans (by decide))
        · exact G.edist_triangle.trans (add_le_add
            (edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn hx) (h0v_le y hy))
        · rw [edist_comm]
          exact G.edist_triangle.trans (add_le_add
            (edist_comm ▸ edist_zero_le_one_of_mem_idealUnion P hn hy) (h0v_le x hx))
        · have hle : H.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 1 := by
            simpa [hH] using (H.edist_le_ediam : H.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ H.ediam)
          exact ((Embedding.induce Dᶜ).toHom.edist_le ⟨x, hx⟩ ⟨y, hy⟩).trans
            (hle.trans (by decide))
      have hm_le : m ≤ 3 := by rw [hdiam] at hG_le; exact_mod_cast hG_le
      exact_mod_cast (by omega : m - 2 ≤ 1)
    · have hG_le : G.ediam ≤ ((d₂ + 2 + 2 : ℕ) : ℕ∞) :=
        ediam_le_add_two_of_two_le_compl_ediam hℓ P hP hincomp hn (hH.trans (by norm_cast))
      have hm_le : m ≤ d₂ + 2 + 2 := by rw [hdiam] at hG_le; exact_mod_cast hG_le
      exact_mod_cast (by omega : m - 2 ≤ d₂ + 2)

end ProductComplementDiameter

end Papers.arxiv_2601_10845
