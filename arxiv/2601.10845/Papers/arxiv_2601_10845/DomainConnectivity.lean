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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Connectivity and Diameter of $n$-Total Graphs Over Ideal Unions

Formalization of Section 2.1 (Remark 2.13, Theorem 2.14, Theorem 2.15, Corollary 2.16,
Theorem 2.17, Theorems 2.20–2.24) of M. AbiHabib and A. Badawi,
*The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`), together with the finite-set
characterization of `minSpanSize` and walk-sum helpers for `nTotalGraph R D n` when `D` is a
union of ideals in a commutative ring.

## Main declarations

* `Papers.arxiv_2601_10845.minSpanSize_eq_sInf_finset_card`: `Finset` characterization of
  `minSpanSize`.
* `Papers.arxiv_2601_10845.mem_idealUnion_mul_left`,
  `Papers.arxiv_2601_10845.walk_idealUnion_sum`,
  `Papers.arxiv_2601_10845.exists_sum_one_of_span_eq_top`: ideal-union walk-sum and spanning
  identities.
* `Papers.arxiv_2601_10845.nTotalGraph_induce_idealUnion_connected_fin`,
  `Papers.arxiv_2601_10845.idealUnion_sum_one_of_connected`,
  `Papers.arxiv_2601_10845.connected_iff_sum_one_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.connected_iff_sum_one_of_odd`,
  `Papers.arxiv_2601_10845.nTotalGraph_idealUnion_connected_iff_reachable`: connectivity
  characterizations over ideal unions.
* `Papers.arxiv_2601_10845.nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_odd`,
  `Papers.arxiv_2601_10845.nTotalGraph_maximalUnion_connected_and_ediam_eq_two_of_odd`:
  connectivity and extended diameter `2` for coprime prime ideals and distinct maximal ideals.
* `Papers.arxiv_2601_10845.connected_of_induce_compl_connected_of_odd`,
  `Papers.arxiv_2601_10845.connected_of_induce_compl_connected_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.connected_iff_exists_span_eq_top_of_odd`,
  `Papers.arxiv_2601_10845.connected_iff_exists_span_eq_top_of_pow_eq_neg_one`,
  `Papers.arxiv_2601_10845.ediam_eq_minSpanSize_of_odd`,
  `Papers.arxiv_2601_10845.connected_and_ediam_eq_minSpanSize_of_odd`,
  `Papers.arxiv_2601_10845.connected_and_ediam_eq_minSpanSize_of_pow_eq_neg_one`: complement
  connectivity transfer, finite-span equivalence, and `ediam = minSpanSize R D = edist 0 1`.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section MinSpanHelpers

/-- Characterization of `minSpanSize R D` as the infimum of cardinalities of finite subsets
`s : Finset R` contained in `D` that span the unit ideal `⊤`. -/
theorem minSpanSize_eq_sInf_finset_card (R : Type*) [CommRing R] (D : Set R) :
    minSpanSize R D = sInf {m : ℕ |
      ∃ s : Finset R, (s : Set R) ⊆ D ∧ Ideal.span (s : Set R) = ⊤ ∧ s.card = m} := by
  classical
  let S₁ : Set ℕ := {m : ℕ | ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤}
  let S₂ : Set ℕ :=
    {m : ℕ | ∃ s : Finset R, (s : Set R) ⊆ D ∧ Ideal.span (s : Set R) = ⊤ ∧ s.card = m}
  have hsub : S₂ ⊆ S₁ := by
    rintro m ⟨s, hsD, hsspan, rfl⟩
    refine ⟨fun i ↦ (s.equivFin.symm i : R), fun i ↦ hsD (s.equivFin.symm i).2, ?_⟩
    have hrange : Set.range (fun i : Fin s.card ↦ (s.equivFin.symm i : R)) = (s : Set R) := by
      ext a
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s.equivFin.symm i).2, fun ha ↦ ⟨s.equivFin ⟨a, ha⟩, ?_⟩⟩
      simp
    rw [hrange, hsspan]
  by_cases h1 : S₁.Nonempty
  · obtain ⟨x, hxD, hxspan⟩ := minSpanSize_spec h1
    let s : Finset R := Finset.univ.image x
    have hscoe : (s : Set R) = Set.range x := by simp [s]
    have hsD : (s : Set R) ⊆ D := hscoe ▸ Set.range_subset_iff.mpr hxD
    have hsspan : Ideal.span (s : Set R) = ⊤ := hscoe ▸ hxspan
    have h2 : S₂.Nonempty := ⟨s.card, s, hsD, hsspan, rfl⟩
    refine le_antisymm (le_csInf h2 fun m hm ↦ Nat.sInf_le (hsub hm)) ?_
    exact (Nat.sInf_le (s := S₂) ⟨s, hsD, hsspan, rfl⟩).trans
      (Finset.card_image_le.trans_eq (Finset.card_fin _))
  · have h2 : ¬ S₂.Nonempty := fun hm ↦ h1 (hm.mono hsub)
    rw [Set.not_nonempty_iff_eq_empty] at h1 h2
    rw [minSpanSize_def]
    change sInf S₁ = sInf S₂
    rw [h1, h2]

/-- If a finite family of elements in `D` spans `⊤` and `D` is closed under left multiplication,
then some finite family of elements in `D` of the same length sums to `1`. -/
theorem exists_sum_one_of_span_eq_top {R : Type*} [CommRing R] {D : Set R} {m : ℕ}
    {x : Fin m → R} (hxD : ∀ r, x r ∈ D) (hdmul : ∀ c y, y ∈ D → c * y ∈ D)
    (hxspan : Ideal.span (Set.range x) = ⊤) :
    ∃ y : Fin m → R, (∀ r, y r ∈ D) ∧ ∑ r, y r = 1 := by
  have h1 : (1 : R) ∈ Ideal.span (Set.range x) := hxspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨fun r ↦ c r * x r, fun r ↦ hdmul (c r) (x r) (hxD r), ?_⟩
  simpa only [smul_eq_mul] using hc

end MinSpanHelpers

section ConnectivityAndDiameter

variable {R ι : Type*} [CommRing R]

/-- A union of ideals in a commutative ring is closed under left ring multiplication. -/
theorem mem_idealUnion_mul_left {P : ι → Ideal R} {c x : R}
    (hx : x ∈ ⋃ i, (P i : Set R)) : c * x ∈ ⋃ i, (P i : Set R) := by
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, (P i).mul_mem_left c hxi⟩

/-- Every walk from `a` to `b` in `n-TG(R)` over a union of ideals yields elements in the union
summing to `b ^ n - (-1) ^ m * a ^ n`, where `m` is the walk length. -/
theorem walk_idealUnion_sum {P : ι → Ideal R} {n : ℕ} {a b : R}
    (w : (nTotalGraph R (⋃ i, (P i : Set R)) n).Walk a b) :
    ∃ m : ℕ, m = w.length ∧ ∃ x : Fin m → R, (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧
      ∑ r, x r = b ^ n - (-1 : R) ^ m * a ^ n := by
  induction w with
  | nil =>
    exact ⟨0, rfl, Fin.elim0, fun r ↦ r.elim0, by simp⟩
  | @cons a c b hadj rest ih =>
    obtain ⟨m, rfl, y, hyD, hysum⟩ := ih
    rw [nTotalGraph_adj] at hadj
    refine ⟨rest.length + 1, rfl, Fin.cons ((-1 : R) ^ rest.length * (a ^ n + c ^ n)) y, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ (fun i ↦ hyD i) r
      exact mem_idealUnion_mul_left hadj.2
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hysum, pow_succ']
      ring

private lemma walk_of_sum_one_of_pow_eq_neg_one {P : ι → Ideal R} {n : ℕ}
    {u v : R} (hu : u ^ n = -1) (huv : u * v = 1)
    {m : ℕ} {y : Fin m → R} (hyD : ∀ r, y r ∈ ⋃ i, (P i : Set R))
    (hysum : ∑ r, y r = 1) (a b : R) :
    ∃ w : (nTotalGraph R (⋃ i, (P i : Set R)) n).Walk a b, w.length ≤ m := by
  let D : Set R := ⋃ i, (P i : Set R)
  let s : ℕ → R := fun k ↦ ∑ r : Fin m, if (r : ℕ) < k then y r else 0
  let z : R := if Even m then b - a else v * b - a
  let t : ℕ → R := fun k ↦ a + z * s k
  let d : ℕ → R := fun k ↦ if Even k then t k else u * t k
  have hs0 : s 0 = 0 := by simp [s]
  have hsm : s m = 1 := by simpa [s, Fin.isLt] using hysum
  have hs_step : ∀ k (hk : k < m), s (k + 1) - s k = y ⟨k, hk⟩ := by
    intro k hk
    dsimp only [s]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin m,
        (if (r : ℕ) < k + 1 then y r else 0) - (if (r : ℕ) < k then y r else 0) =
          if r = ⟨k, hk⟩ then y r else 0 := by
      intro r
      rcases lt_trichotomy (r : ℕ) k with hr | hr | hr
      · have hne : r ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hr
        simp [hr, Nat.lt_succ_of_lt hr, hne]
      · obtain rfl : r = ⟨k, hk⟩ := Fin.ext hr
        simp
      · have hne : r ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hr
        have hr1 : ¬ (r : ℕ) < k := by omega
        have hr2 : ¬ (r : ℕ) < k + 1 := by omega
        simp [hr1, hr2, hne]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
    simp
  have hd0 : d 0 = a := by simp [d, t, hs0]
  have hdm : d m = b := by
    dsimp only [d, t]
    rw [hsm, mul_one]
    by_cases hm : Even m
    · simp [hm, z]
    · simp only [hm, ite_false, z]
      calc
        u * (a + (v * b - a)) = (u * v) * b := by ring
        _ = b := by rw [huv, one_mul]
  have hadj_step : ∀ k (hk : k < m), (d k) ^ n + (d (k + 1)) ^ n ∈ D := by
    intro k hk
    have htdiff : t (k + 1) - t k ∈ D := by
      have heq : t (k + 1) - t k = z * y ⟨k, hk⟩ := by
        dsimp only [t]; rw [← hs_step k hk]; ring
      exact heq ▸ mem_idealUnion_mul_left (hyD ⟨k, hk⟩)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp htdiff
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (t (k + 1)) (t k) n
    have hpow_diff : (t (k + 1)) ^ n - (t k) ^ n ∈ P i := hq ▸ (P i).mul_mem_right q hi
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_cases he : Even k
    · have he1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using he
      have hsum : (d k) ^ n + (d (k + 1)) ^ n = -((t (k + 1)) ^ n - (t k) ^ n) := by
        simp only [d, he, he1, ite_true, ite_false, mul_pow, hu]; ring
      exact hsum ▸ (P i).neg_mem hpow_diff
    · have he1 : Even (k + 1) := by simpa [Nat.even_add_one] using he
      have hsum : (d k) ^ n + (d (k + 1)) ^ n = (t (k + 1)) ^ n - (t k) ^ n := by
        simp only [d, he, he1, ite_true, ite_false, mul_pow, hu]; ring
      exact hsum ▸ hpow_diff
  have hwalk : ∀ k ≤ m, ∃ p : (nTotalGraph R D n).Walk (d 0) (d k), p.length ≤ k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨.nil, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hk)
      by_cases heq : d k = d (k + 1)
      · exact ⟨p.copy rfl heq, by simpa using hp.trans (Nat.le_succ k)⟩
      · have hadj : (nTotalGraph R D n).Adj (d k) (d (k + 1)) :=
          (nTotalGraph_adj R D n).mpr ⟨heq, hadj_step k hk⟩
        exact ⟨p.concat hadj, by simpa using Nat.succ_le_succ hp⟩
  obtain ⟨w, hw⟩ := hwalk m le_rfl
  exact ⟨w.copy hd0 hdm, by simpa using hw⟩

private lemma edist_zero_one_ge_minSpanSize {P : ι → Ideal R} {n : ℕ} (hn : 1 ≤ n) :
    (minSpanSize R (⋃ i, (P i : Set R)) : ℕ∞) ≤
      (nTotalGraph R (⋃ i, (P i : Set R)) n).edist 0 1 := by
  refine le_iInf fun w ↦ ?_
  obtain ⟨m, rfl, x, hxD, hxsum⟩ := walk_idealUnion_sum w
  have hx1 : ∑ r, x r = 1 := by simpa [zero_pow (by omega : n ≠ 0), one_pow] using hxsum
  have hspan : Ideal.span (Set.range x) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun _ ↦ 1, by simpa using hx1⟩
  exact_mod_cast minSpanSize_le hxD hspan

private lemma ediam_and_edist_zero_one_of_pow_eq_neg_one {P : ι → Ideal R} {n : ℕ} (hn : 1 ≤ n)
    {u v : R} (hu : u ^ n = -1) (huv : u * v = 1)
    (hspan : ∃ m : ℕ, ∃ x : Fin m → R,
      (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (minSpanSize R (⋃ i, (P i : Set R)) : ℕ∞) ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (nTotalGraph R (⋃ i, (P i : Set R)) n).edist 0 1 := by
  let D : Set R := ⋃ i, (P i : Set R)
  let G := nTotalGraph R D n
  obtain ⟨x, hxD, hxspan⟩ := minSpanSize_spec hspan
  obtain ⟨y, hyD, hysum⟩ :=
    exists_sum_one_of_span_eq_top hxD (fun c z hz ↦ mem_idealUnion_mul_left hz) hxspan
  have hwalk_le : ∀ a b : R, ∃ w : G.Walk a b, w.length ≤ minSpanSize R D :=
    fun a b ↦ walk_of_sum_one_of_pow_eq_neg_one hu huv hyD hysum a b
  have hconn : G.Connected := by
    rw [connected_iff]
    exact ⟨fun a b ↦ ⟨(hwalk_le a b).choose⟩, ⟨0⟩⟩
  have hle : G.ediam ≤ minSpanSize R D := by
    refine ediam_le_of_edist_le fun a b ↦ ?_
    obtain ⟨w, hw⟩ := hwalk_le a b
    exact (edist_le w).trans (by exact_mod_cast hw)
  have hge : (minSpanSize R D : ℕ∞) ≤ G.edist 0 1 := edist_zero_one_ge_minSpanSize hn
  have hdiam : G.ediam = minSpanSize R D := le_antisymm hle (hge.trans edist_le_ediam)
  exact ⟨hconn, hdiam, le_antisymm (hdiam ▸ hge) edist_le_ediam⟩

/-- For a nonempty finite union `D` of ideals and `1 ≤ n`, the induced subgraph `n-TG(D)` is
connected. -/
theorem nTotalGraph_induce_idealUnion_connected_fin {k : ℕ} (hk : 2 ≤ k)
    (P : Fin k → Ideal R) {n : ℕ} (hn : 1 ≤ n) :
    ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact nTotalGraph_induce_idealUnion_connected P hn

/-- If the `n`-total graph over a union of ideals is connected and `1 ≤ n`, then `1` is a finite
sum of elements from the union. -/
theorem idealUnion_sum_one_of_connected (P : ι → Ideal R) {n : ℕ} (hn : 1 ≤ n)
    (hconn : (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected) :
    ∃ m : ℕ, ∃ x : Fin m → R, (∀ i, x i ∈ ⋃ j, (P j : Set R)) ∧ ∑ i, x i = 1 := by
  obtain ⟨w⟩ := hconn 0 1
  obtain ⟨m, _, x, hxD, hxsum⟩ := walk_idealUnion_sum w
  refine ⟨m, x, hxD, ?_⟩
  simpa [zero_pow (by omega : n ≠ 0), one_pow] using hxsum

/-- When `1 ≤ n` and `-1` is an `n`-th power in `R`, the `n`-total graph over a union of ideals
is connected iff `1` is a finite sum of elements from the union. -/
theorem connected_iff_sum_one_of_pow_eq_neg_one (P : ι → Ideal R) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : R, u ^ n = -1) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R, (∀ i, x i ∈ ⋃ j, (P j : Set R)) ∧ ∑ i, x i = 1 := by
  refine ⟨idealUnion_sum_one_of_connected P hn, ?_⟩
  rintro ⟨m, y, hyD, hysum⟩
  obtain ⟨u, hu⟩ := hu
  let v : R := -u ^ (n - 1)
  have huv : u * v = 1 := by
    dsimp only [v]
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hn, hu, neg_neg]
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
  obtain ⟨w, _⟩ := walk_of_sum_one_of_pow_eq_neg_one hu huv hyD hysum a b
  exact ⟨w⟩

/-- When `n` is odd, the `n`-total graph over a union of ideals is connected iff `1` is a finite
sum of elements from the union. -/
theorem connected_iff_sum_one_of_odd (P : ι → Ideal R) {n : ℕ} (hn : Odd n) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R, (∀ i, x i ∈ ⋃ j, (P j : Set R)) ∧ ∑ i, x i = 1 :=
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  connected_iff_sum_one_of_pow_eq_neg_one P hn1 ⟨-1, hn.neg_one_pow⟩

/-- The `n`-total graph over a union of ideals is connected iff `1` is reachable from `0`. -/
theorem nTotalGraph_idealUnion_connected_iff_reachable (P : ι → Ideal R) (n : ℕ) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Reachable 0 1 := by
  refine ⟨fun hc ↦ hc 0 1, fun hr ↦ ?_⟩
  let D : Set R := ⋃ i, (P i : Set R)
  let G := nTotalGraph R D n
  have hscale : ∀ {a b : R}, G.Walk a b → ∀ w : R, G.Reachable (w * a) (w * b) := by
    intro a b p
    induction p with
    | nil => intro _; exact Reachable.rfl
    | @cons a c b hadj _ ih =>
      intro w
      rw [nTotalGraph_adj] at hadj
      have hmem : (w * a) ^ n + (w * c) ^ n ∈ D := by
        have heq : (w * a) ^ n + (w * c) ^ n = w ^ n * (a ^ n + c ^ n) := by ring
        exact heq ▸ mem_idealUnion_mul_left hadj.2
      by_cases heq : w * a = w * c
      · exact heq ▸ ih w
      · exact (Adj.reachable ((nTotalGraph_adj R D n).mpr ⟨heq, hmem⟩)).trans (ih w)
  obtain ⟨p⟩ := hr
  have h0w : ∀ w : R, G.Reachable 0 w := fun w ↦ by
    simpa only [mul_zero, mul_one] using hscale p w
  rw [connected_iff]
  exact ⟨fun a b ↦ (h0w a).symm.trans (h0w b), ⟨0⟩⟩

/-- If `D` is a union of prime ideals containing two coprime ideals, `1 ≤ n`, and `-1` is an
`n`-th power in `R`, then `n-TG(R)` is connected with extended diameter `2`. -/
theorem nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : R, u ^ n = -1) (hcop : ∃ i j, i ≠ j ∧ IsCoprime (P i) (P j)) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam = 2 := by
  let D : Set R := ⋃ i, (P i : Set R)
  let G := nTotalGraph R D n
  obtain ⟨u, hu⟩ := hu
  obtain ⟨i, j, _, hij⟩ := hcop
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := hij.exists
  have h01_ne : (0 : R) ≠ 1 := fun h01 ↦
    (hP i).ne_top ((P i).eq_top_iff_one.mpr (h01 ▸ (P i).zero_mem))
  have h01_nadj : ¬ G.Adj 0 1 := by
    intro hadj
    rw [nTotalGraph_adj, zero_pow (by omega : n ≠ 0), zero_add, one_pow] at hadj
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hadj.2
    exact (hP r).ne_top ((P r).eq_top_iff_one.mpr hr)
  have hadj_w : ∀ x y : R,
      x ^ n + (u * x * p₁ + u * y * p₂) ^ n ∈ D ∧
        (u * x * p₁ + u * y * p₂) ^ n + y ^ n ∈ D := by
    intro x y
    let w : R := u * x * p₁ + u * y * p₂
    have hw_ux : w - u * x ∈ P j := by
      have heq : w - u * x = (u * y - u * x) * p₂ + u * x * (p₁ + p₂ - 1) := by
        dsimp only [w]; ring
      rw [hp12, sub_self, mul_zero, add_zero] at heq
      exact heq ▸ (P j).mul_mem_left _ hp₂
    have hw_uy : w - u * y ∈ P i := by
      have heq : w - u * y = (u * x - u * y) * p₁ + u * y * (p₁ + p₂ - 1) := by
        dsimp only [w]; ring
      rw [hp12, sub_self, mul_zero, add_zero] at heq
      exact heq ▸ (P i).mul_mem_left _ hp₁
    obtain ⟨q₁, hq₁⟩ := sub_dvd_pow_sub_pow w (u * x) n
    obtain ⟨q₂, hq₂⟩ := sub_dvd_pow_sub_pow w (u * y) n
    have hx_mem : x ^ n + w ^ n ∈ P j := by
      have hpow : w ^ n - (u * x) ^ n ∈ P j := hq₁ ▸ (P j).mul_mem_right q₁ hw_ux
      have heq : x ^ n + w ^ n = w ^ n - (u * x) ^ n := by
        rw [mul_pow, hu, neg_one_mul, sub_neg_eq_add, add_comm]
      exact heq ▸ hpow
    have hy_mem : w ^ n + y ^ n ∈ P i := by
      have hpow : w ^ n - (u * y) ^ n ∈ P i := hq₂ ▸ (P i).mul_mem_right q₂ hw_uy
      have heq : w ^ n + y ^ n = w ^ n - (u * y) ^ n := by
        rw [mul_pow, hu, neg_one_mul, sub_neg_eq_add]
      exact heq ▸ hpow
    exact ⟨Set.mem_iUnion.mpr ⟨j, hx_mem⟩, Set.mem_iUnion.mpr ⟨i, hy_mem⟩⟩
  have hedist_le : ∀ x y : R, G.edist x y ≤ 2 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · let w : R := u * x * p₁ + u * y * p₂
      obtain ⟨hxw, hwy⟩ := hadj_w x y
      by_cases hxw_eq : x = w
      · exact (edist_eq_one_iff_adj.mpr ((nTotalGraph_adj R D n).mpr
          ⟨hxy, hxw_eq ▸ hwy⟩)).le.trans (by decide)
      · by_cases hwy_eq : w = y
        · exact (edist_eq_one_iff_adj.mpr ((nTotalGraph_adj R D n).mpr
            ⟨hxy, hwy_eq ▸ hxw⟩)).le.trans (by decide)
        · have hadj1 : G.Adj x w := (nTotalGraph_adj R D n).mpr ⟨hxw_eq, hxw⟩
          have hadj2 : G.Adj w y := (nTotalGraph_adj R D n).mpr ⟨hwy_eq, hwy⟩
          exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans_eq (by simp)
  have hconn : G.Connected := by
    rw [connected_iff]
    exact ⟨fun x y ↦ reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) (hedist_le x y)),
      ⟨0⟩⟩
  have h2_le : (2 : ℕ∞) ≤ G.edist 0 1 := by
    by_contra! hlt
    rw [show (2 : ℕ∞) = 1 + 1 from rfl] at hlt
    have hle1 : G.edist 0 1 ≤ 1 := Order.le_of_lt_add_one hlt
    rw [edist_le_one_iff_adj_or_eq] at hle1
    exact hle1.elim h01_nadj h01_ne
  exact ⟨hconn, le_antisymm (ediam_le_of_edist_le hedist_le) (h2_le.trans edist_le_ediam)⟩

/-- If `D` is a union of prime ideals containing two coprime ideals and `n` is odd, then
`n-TG(R)` is connected with extended diameter `2`. -/
theorem nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_odd
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) {n : ℕ} (hn : Odd n)
    (hcop : ∃ i j, i ≠ j ∧ IsCoprime (P i) (P j)) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam = 2 :=
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one
    P hP hn1 ⟨-1, hn.neg_one_pow⟩ hcop

/-- If `D` is a union of at least two pairwise distinct maximal ideals and `n` is odd, then
`n-TG(R)` is connected with extended diameter `2`. -/
theorem nTotalGraph_maximalUnion_connected_and_ediam_eq_two_of_odd {k : ℕ} (hk : 2 ≤ k)
    (M : Fin k → Ideal R) (hM : ∀ i, (M i).IsMaximal)
    (hneq : Pairwise (fun i j ↦ M i ≠ M j)) {n : ℕ} (hn : Odd n) :
    (nTotalGraph R (⋃ i, (M i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (M i : Set R)) n).ediam = 2 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hcop : ∃ i j : Fin k, i ≠ j ∧ IsCoprime (M i) (M j) :=
    ⟨i₀, i₁, hi01, @Ideal.isCoprime_of_isMaximal _ _ _ _ (hM i₀) (hM i₁) (hneq hi01)⟩
  exact nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_odd
    M (fun i ↦ (hM i).isPrime) hn hcop

private lemma not_isIdeal_of_pairwise_incomparable {k : ℕ} (hk : 2 ≤ k)
    (P : Fin k → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) :
    ¬ ∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [iUnion_prime_eq_ideal_iff_exists_greatest P hP]
  rintro ⟨i₀, hi₀⟩
  obtain ⟨j, hjne⟩ : ∃ j : Fin k, j ≠ i₀ := by
    by_cases h0 : i₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [h0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  exact hincomp hjne (hi₀ j)

private lemma connected_of_induce_and_cross_adj {D : Set R} {n : ℕ}
    (hD : ((nTotalGraph R D n).induce D).Connected)
    (hDc : ((nTotalGraph R D n).induce Dᶜ).Connected)
    {x₀ y₀ : R} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ Dᶜ)
    (hadj : (nTotalGraph R D n).Adj x₀ y₀) :
    (nTotalGraph R D n).Connected := by
  classical
  let G := nTotalGraph R D n
  have hwalk_D : ∀ x ∈ D, G.Reachable x x₀ := fun x hx ↦
    ⟨(hD ⟨x, hx⟩ ⟨x₀, hx₀⟩).some.map (Embedding.induce D).toHom⟩
  have hwalk_Dc : ∀ y ∈ Dᶜ, G.Reachable y₀ y := fun y hy ↦
    ⟨(hDc ⟨y₀, hy₀⟩ ⟨y, hy⟩).some.map (Embedding.induce Dᶜ).toHom⟩
  have hreach_x0 : ∀ z : R, G.Reachable x₀ z := fun z ↦
    if hz : z ∈ D then (hwalk_D z hz).symm else hadj.reachable.trans (hwalk_Dc z hz)
  rw [connected_iff]
  exact ⟨fun a b ↦ (hreach_x0 a).symm.trans (hreach_x0 b), ⟨0⟩⟩

/-- If `n` is odd and the complement subgraph `n-TG(R \ D)` over a finite union of at least two
incomparable prime ideals is connected, then `n-TG(R)` is connected. -/
theorem connected_of_induce_compl_connected_of_odd {k : ℕ} (hk : 2 ≤ k)
    (P : Fin k → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : Odd n)
    (hconn : ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce
      (⋃ i, (P i : Set R))ᶜ).Connected) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by obtain ⟨k', rfl⟩ := hn; omega
  have hnot := not_isIdeal_of_pairwise_incomparable hk P hP hincomp
  obtain ⟨x₀, hx₀, y₀, hy₀, hadj⟩ := exists_adj_mem_notMem_of_odd P hP hnot hn
  exact connected_of_induce_and_cross_adj
    (nTotalGraph_induce_idealUnion_connected_fin hk P hn1) hconn hx₀ hy₀ hadj

/-- If `1 ≤ n`, `-1` is an `n`-th power in `R`, and the complement subgraph `n-TG(R \ D)` over
a finite union of at least two incomparable prime ideals is connected, then `n-TG(R)` is
connected. -/
theorem connected_of_induce_compl_connected_of_pow_eq_neg_one {k : ℕ} (hk : 2 ≤ k)
    (P : Fin k → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : R, u ^ n = -1)
    (hconn : ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce
      (⋃ i, (P i : Set R))ᶜ).Connected) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu⟩ := hu
  have hnot := not_isIdeal_of_pairwise_incomparable hk P hP hincomp
  obtain ⟨x₀, hx₀, y₀, hy₀, hadj⟩ := exists_adj_mem_notMem_of_pow_eq_neg_one P hP hnot hn hu
  exact connected_of_induce_and_cross_adj
    (nTotalGraph_induce_idealUnion_connected_fin hk P hn) hconn hx₀ hy₀ hadj

/-- When `1 ≤ n` and `-1` is an `n`-th power in `R`, `n-TG(R)` over a union of ideals `D` is
connected iff finitely many elements of `D` generate the unit ideal `⊤`. -/
theorem connected_iff_exists_span_eq_top_of_pow_eq_neg_one (P : ι → Ideal R) {n : ℕ}
    (hn : 1 ≤ n) (hu : ∃ u : R, u ^ n = -1) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R,
        (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤ := by
  rw [connected_iff_sum_one_of_pow_eq_neg_one P hn hu]
  constructor
  · rintro ⟨m, x, hxD, hxsum⟩
    refine ⟨m, x, hxD, (Ideal.eq_top_iff_one _).mpr ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun _ ↦ 1, by simpa using hxsum⟩
  · rintro ⟨m, x, hxD, hxspan⟩
    exact ⟨m, exists_sum_one_of_span_eq_top hxD
      (fun c y hy ↦ mem_idealUnion_mul_left hy) hxspan⟩

/-- When `n` is odd, `n-TG(R)` over a union of ideals `D` is connected iff finitely many
elements of `D` generate the unit ideal `⊤`. -/
theorem connected_iff_exists_span_eq_top_of_odd (P : ι → Ideal R) {n : ℕ} (hn : Odd n) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
      ∃ m : ℕ, ∃ x : Fin m → R,
        (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤ :=
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  connected_iff_exists_span_eq_top_of_pow_eq_neg_one P hn1 ⟨-1, hn.neg_one_pow⟩

/-- When `1 ≤ n`, `-1` is an `n`-th power in `R`, and finitely many elements of a union of ideals
`D` generate the unit ideal, `n-TG(R)` is connected with extended diameter equal to
`minSpanSize R D` and to `edist 0 1`. -/
theorem connected_and_ediam_eq_minSpanSize_of_pow_eq_neg_one (P : ι → Ideal R) {n : ℕ}
    (hn : 1 ≤ n) (hu : ∃ u : R, u ^ n = -1)
    (hspan : ∃ m : ℕ, ∃ x : Fin m → R,
      (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (minSpanSize R (⋃ i, (P i : Set R)) : ℕ∞) ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (nTotalGraph R (⋃ i, (P i : Set R)) n).edist 0 1 := by
  obtain ⟨u, hu⟩ := hu
  have huv : u * (-u ^ (n - 1)) = 1 := by
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hn, hu, neg_neg]
  exact ediam_and_edist_zero_one_of_pow_eq_neg_one hn hu huv hspan

/-- When `n` is odd and finitely many elements of a union of ideals `D` generate the unit ideal,
`n-TG(R)` is connected with extended diameter equal to `minSpanSize R D` and to
`edist 0 1`. -/
theorem connected_and_ediam_eq_minSpanSize_of_odd (P : ι → Ideal R) {n : ℕ} (hn : Odd n)
    (hspan : ∃ m : ℕ, ∃ x : Fin m → R,
      (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (minSpanSize R (⋃ i, (P i : Set R)) : ℕ∞) ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (nTotalGraph R (⋃ i, (P i : Set R)) n).edist 0 1 :=
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  connected_and_ediam_eq_minSpanSize_of_pow_eq_neg_one P hn1 ⟨-1, hn.neg_one_pow⟩ hspan

/-- When `n` is odd and finitely many elements of a union of ideals `D` generate the unit ideal,
`n-TG(R)` has extended diameter equal to `minSpanSize R D` and to `edist 0 1`. -/
theorem ediam_eq_minSpanSize_of_odd (P : ι → Ideal R) {n : ℕ} (hn : Odd n)
    (hspan : ∃ m : ℕ, ∃ x : Fin m → R,
      (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ Ideal.span (Set.range x) = ⊤) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (minSpanSize R (⋃ i, (P i : Set R)) : ℕ∞) ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam =
        (nTotalGraph R (⋃ i, (P i : Set R)) n).edist 0 1 :=
  (connected_and_ediam_eq_minSpanSize_of_odd P hn hspan).2

end ConnectivityAndDiameter

end Papers.arxiv_2601_10845
