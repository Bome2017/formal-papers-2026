module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2601_10830.CyclicDegreeTree

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Orbit-Tree Distances, Exact Prime-Power Divisibility, and Nilpotency Indices

Shared graph-diameter, orbit-tree path separation, exact prime-power divisibility
($p^a \parallel n$), nilpotency index (`powNilIndex`), and Section 3 root-distance foundations
for Ayman Badawi, *On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`).

## Main declarations

* `SimpleGraph.Iso.ediam_eq`, `SimpleGraph.Iso.diam_eq`,
  `SimpleGraph.diam_completeBipartiteGraph_fin_one`: graph-isomorphism invariance of diameter and
  diameters of stars $K_{1, m}$.
* `SimpleGraph.orbitGraph_dist_le_of_iterate`, `SimpleGraph.orbitGraph_exists_path_of_orbitHit`,
  `SimpleGraph.orbitHit_iterate_sub_eq`, `SimpleGraph.isPath_append_reverse_of_disjoint`,
  `SimpleGraph.orbitGraph_dist_eq_add_of_penultimate_ne`: explicit iterate paths and branch-disjoint
  distance addition in orbit trees.
* `ExactPrimePowDvd`, `powNilIndex`: exact prime-power divisibility $p^a \parallel n$ and
  minimal positive exponent $w$ with $n \mid k^w$.
* `ZMod.dist_mGraph_zero_eq_least`, `ZMod.dist_mGraph_one_and_neg_one_zero`,
  `ZMod.diam_mGraph_le_two_mul_powNilIndex`: root distances and the $2w$ diameter bound.
* `ZMod.mGraph_iso_completeBipartite_of_dvd`, `ZMod.diam_mGraph_of_two_mul_pow_ne_zero`,
  `ZMod.powNilIndex_ge_two_of_gcd_ne`: reusable $m$-graph star isomorphism and `2w` criterion.

## Source correspondence

* `Badawi_m_graph_finite_abelian_group.tex`:
  * `\label{D1}`: `ZMod.dist_mGraph_zero_eq_least`, `ZMod.dist_mGraph_one_and_neg_one_zero`,
    `ZMod.diam_mGraph_le_two_mul_powNilIndex`.
  * Exact prime-power definition ($p^a \parallel n$): `ExactPrimePowDvd`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

namespace SimpleGraph

open _root_.SimpleGraph

/-- Graph isomorphism preserves extended diameter. -/
theorem Iso.ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.ediam = G.ediam := by
  simp only [_root_.SimpleGraph.ediam, _root_.SimpleGraph.eccent]
  apply le_antisymm
  · refine iSup_le fun w ↦ iSup_le fun w' ↦ ?_
    calc
      H.edist w w' = H.edist (e (e.symm w)) (e (e.symm w')) := by simp
      _ = G.edist (e.symm w) (e.symm w') := e.edist_eq _ _
      _ ≤ ⨆ v, G.edist (e.symm w) v := le_iSup (fun v ↦ G.edist (e.symm w) v) (e.symm w')
      _ ≤ ⨆ u, ⨆ v, G.edist u v := le_iSup (fun u ↦ ⨆ v, G.edist u v) (e.symm w)
  · refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
    rw [← e.edist_eq u v]
    exact (le_iSup (fun y ↦ H.edist (e u) y) (e v)).trans
      (le_iSup (fun x ↦ ⨆ y, H.edist x y) (e u))

/-- Graph isomorphism preserves diameter. -/
theorem Iso.diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.diam = G.diam := by
  simp only [_root_.SimpleGraph.diam, Iso.ediam_eq e]

/-- Diameter of `completeBipartiteGraph (Fin 1) (Fin m)` when `1 ≤ m`. -/
theorem diam_completeBipartiteGraph_fin_one {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin 1) (Fin m)).diam = if m = 1 then 1 else 2 := by
  let G := completeBipartiteGraph (Fin 1) (Fin m)
  split_ifs with hm1
  · subst hm1
    have : Nontrivial (Fin 1 ⊕ Fin 1) := ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩⟩
    rw [_root_.SimpleGraph.diam_eq_one]
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x; fin_cases y; simp
    · simp
    · simp
    · fin_cases x; fin_cases y; simp
  · have hm2 : 2 ≤ m := by omega
    have hconn : G.Connected := by
      refine Connected.mk fun x y ↦ ?_
      have h0 : ∀ z : Fin 1 ⊕ Fin m, G.Reachable (Sum.inl 0) z := by
        rintro (a | b)
        · fin_cases a; rfl
        · exact Adj.reachable (by simp [G])
      exact (h0 x).symm.trans (h0 y)
    have hle : G.diam ≤ 2 := by
      have hed : G.ediam ≤ 2 := by
        refine ediam_le_of_edist_le fun x y ↦ ?_
        rcases x with a | a <;> rcases y with b | b
        · fin_cases a; fin_cases b; simp
        · exact (edist_eq_one_iff_adj.mpr (by simp [G])).le.trans (by decide)
        · exact (edist_eq_one_iff_adj.mpr (by simp [G])).le.trans (by decide)
        · by_cases hab : a = b
          · subst hab; simp
          · refine (G.edist_triangle (v := Sum.inl 0)).trans ?_
            have h1 : G.edist (Sum.inr a) (Sum.inl 0) = 1 :=
              edist_eq_one_iff_adj.mpr (by simp [G])
            have h2 : G.edist (Sum.inl 0) (Sum.inr b) = 1 :=
              edist_eq_one_iff_adj.mpr (by simp [G])
            rw [h1, h2]
            norm_num
      have hed_ne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed
      have hnat : (G.diam : ℕ∞) ≤ 2 := by rwa [G.natCast_diam_eq_ediam_iff.mpr hed_ne]
      exact Nat.cast_le.mp hnat
    have hge : 2 ≤ G.diam := by
      let u : Fin 1 ⊕ Fin m := Sum.inr ⟨0, by omega⟩
      let v : Fin 1 ⊕ Fin m := Sum.inr ⟨1, by omega⟩
      have huv : u ≠ v := by simp [u, v]
      have hnadj : ¬ G.Adj u v := by simp [G, u, v]
      have h1lt : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
      have hed_ne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
      exact (Nat.succ_le_of_lt h1lt).trans (G.dist_le_diam hed_ne)
    exact le_antisymm hle hge

/-! ### Orbit-tree path and branch-separation lemmas -/

/-- Distance bound in `orbitGraph f` from any iterate identity `(f^[r]) x = z`. -/
theorem orbitGraph_dist_le_of_iterate {α : Type*} (f : α → α) {x z : α} :
    ∀ {r : ℕ}, (f^[r]) x = z → (orbitGraph f).dist x z ≤ r := by
  intro r
  induction r generalizing x with
  | zero =>
    intro hr
    rw [Function.iterate_zero, id_eq] at hr
    subst hr
    simp
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply] at hr
    have hle := ih hr
    by_cases hfx : x = f x
    · rw [← hfx] at hle
      exact hle.trans (Nat.le_succ r)
    · have hadj : (orbitGraph f).Adj x (f x) := (orbitGraph_adj f).mpr ⟨hfx, Or.inl rfl⟩
      have htri := hadj.reachable.dist_triangle_left z
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      omega

/-- Explicit iterate path from `x` to `z` of length `orbitHit f z hreach x`. -/
theorem orbitGraph_exists_path_of_orbitHit {α : Type*} (f : α → α) (z : α)
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (x : α) :
    ∃ p : (orbitGraph f).Walk x z,
      p.IsPath ∧ p.length = orbitHit f z hreach x ∧
      ∀ j : ℕ, j ≤ p.length → p.getVert j = (f^[j]) x := by
  classical
  have hwalk : ∀ (r : ℕ) (y : α), orbitHit f z hreach y = r →
      ∃ p : (orbitGraph f).Walk y z, p.IsPath ∧ p.length = r ∧
        ∀ j : ℕ, j ≤ p.length → p.getVert j = (f^[j]) y := by
    intro r
    induction r with
    | zero =>
      intro y hy
      have hyz : y = z := (orbitHit_eq_zero_iff f z hreach).mp hy
      subst hyz
      refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      simp
    | succ r ih =>
      intro y hy
      have hyz : y ≠ z := fun h ↦ by
        rw [h, (orbitHit_eq_zero_iff f z hreach).mpr rfl] at hy
        omega
      have hhit_fy : orbitHit f z hreach (f y) = r := by
        rw [orbitHit_apply_eq_sub_one f z hreach hyz, hy]
        omega
      obtain ⟨q, hq_path, hq_len, hq_get⟩ := ih (f y) hhit_fy
      have hfy_ne : y ≠ f y := fun heq ↦ by
        have hhit_eq := congrArg (orbitHit f z hreach) heq
        rw [hy, hhit_fy] at hhit_eq
        omega
      have hadj : (orbitGraph f).Adj y (f y) := (orbitGraph_adj f).mpr ⟨hfy_ne, Or.inl rfl⟩
      have hy_not_mem : y ∉ q.support := by
        intro hmem
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        rw [hq_get j hj_le] at hj_eq
        have hle : orbitHit f z hreach y ≤ r - j := by
          refine orbitHit_min f z hreach ?_
          have hiter := orbitHit_iterate_eq f z hreach (f y)
          rw [hhit_fy] at hiter
          have hadd : (f^[r - j]) y = (f^[r - j + j]) (f y) := by
            conv_lhs => rw [← hj_eq]
            rw [Function.iterate_add_apply]
          rw [Nat.sub_add_cancel (hq_len ▸ hj_le)] at hadd
          exact hadd.trans hiter
        omega
      refine ⟨Walk.cons hadj q, hq_path.cons hy_not_mem, by simp [hq_len], fun j hj ↦ ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Walk.length_cons] at hj
        rw [Walk.getVert_cons _ hadj (Nat.succ_ne_zero j'), Nat.succ_sub_one,
          hq_get j' (Nat.le_of_succ_le_succ hj), Function.iterate_succ_apply]
  exact hwalk (orbitHit f z hreach x) x rfl

/-- Hitting time decreases by `j` along the first `j ≤ orbitHit f z hreach x` iterates. -/
theorem orbitHit_iterate_sub_eq {α : Type*} (f : α → α) (z : α)
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (x : α)
    {j : ℕ} (hj : j ≤ orbitHit f z hreach x) :
    orbitHit f z hreach ((f^[j]) x) = orbitHit f z hreach x - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < orbitHit f z hreach x := Nat.lt_of_succ_le hj
    have hne : (f^[j]) x ≠ z := fun hz ↦ by
      have := orbitHit_min f z hreach hz
      omega
    rw [Function.iterate_succ_apply', orbitHit_apply_eq_sub_one f z hreach hne, ih hlt.le]
    omega

/-- Concatenation of two paths meeting only at their shared endpoint `z` is a path. -/
theorem isPath_append_reverse_of_disjoint {V : Type*} {G : SimpleGraph V} {x y z : V}
    {px : G.Walk x z} {py : G.Walk y z} (hpx : px.IsPath) (hpy : py.IsPath) (hyz : y ≠ z)
    (hdisj : ∀ v ∈ px.support, v ∈ py.support → v = z) :
    (px.append py.reverse).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hpx.support_nodup, hpy.reverse.support_nodup.tail, fun v hvx hvy ↦ ?_⟩
  have hv_rev : v ∈ py.reverse.support := List.mem_of_mem_tail hvy
  have hv_py : v ∈ py.support := by rwa [Walk.support_reverse, List.mem_reverse] at hv_rev
  have hvz := hdisj v hvx hv_py
  subst hvz
  have htail : ∀ (pr : G.Walk v y), pr.IsPath → v ≠ y → v ∉ pr.support.tail := by
    intro pr hpr hvy'
    cases pr with
    | nil => exact (hvy' rfl).elim
    | cons hadj r => exact ((Walk.cons_isPath_iff hadj r).mp hpr).2
  exact htail py.reverse hpy.reverse hyz.symm hvy

/-- In an orbit tree rooted at `z`, if `y ≠ z` and the penultimate vertices before `z`
differ, then `(orbitGraph f).dist x y = orbitHit f z hreach x + orbitHit f z hreach y`. -/
theorem orbitGraph_dist_eq_add_of_penultimate_ne {α : Type*} (f : α → α) (z : α)
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) {x y : α}
    (hy : y ≠ z)
    (hne : (f^[orbitHit f z hreach x - 1]) x ≠ (f^[orbitHit f z hreach y - 1]) y) :
    (orbitGraph f).dist x y = orbitHit f z hreach x + orbitHit f z hreach y := by
  have htree := orbitGraph_isTree_of_forall_iterate f z hreach hfz
  obtain ⟨px, hpx_path, hpx_len, hpx_get⟩ :=
    orbitGraph_exists_path_of_orbitHit f z hreach x
  obtain ⟨py, hpy_path, hpy_len, hpy_get⟩ :=
    orbitGraph_exists_path_of_orbitHit f z hreach y
  have hpath := isPath_append_reverse_of_disjoint hpx_path hpy_path hy fun v hvx hvy ↦ by
    obtain ⟨a, rfl, ha_le⟩ := Walk.mem_support_iff_exists_getVert.mp hvx
    obtain ⟨b, hvb, hb_le⟩ := Walk.mem_support_iff_exists_getVert.mp hvy
    rw [hpx_get a ha_le] at hvb ⊢
    rw [hpy_get b hb_le] at hvb
    by_contra hvz
    have ha_lt : a < orbitHit f z hreach x := by
      rcases lt_or_eq_of_le (hpx_len ▸ ha_le) with h | h
      · exact h
      · exfalso; apply hvz; rw [h]; exact orbitHit_iterate_eq f z hreach x
    have hb_lt : b < orbitHit f z hreach y := by
      rcases lt_or_eq_of_le (hpy_len ▸ hb_le) with h | h
      · exact h
      · exfalso; apply hvz; rw [← hvb, h]; exact orbitHit_iterate_eq f z hreach y
    have hv_hit_x := orbitHit_iterate_sub_eq f z hreach x ha_lt.le
    have hv_hit_y := orbitHit_iterate_sub_eq f z hreach y hb_lt.le
    have hx_sub : (f^[orbitHit f z hreach ((f^[a]) x) - 1]) ((f^[a]) x) =
        (f^[orbitHit f z hreach x - 1]) x := by
      rw [hv_hit_x, ← Function.iterate_add_apply]
      congr 1; omega
    have hy_sub : (f^[orbitHit f z hreach ((f^[b]) y) - 1]) ((f^[b]) y) =
        (f^[orbitHit f z hreach y - 1]) y := by
      rw [hv_hit_y, ← Function.iterate_add_apply]
      congr 1; omega
    rw [← hx_sub, ← hvb, hy_sub] at hne
    exact hne rfl
  have hlen := IsTree.isPath_length_eq_dist htree hpath
  rw [Walk.length_append, Walk.length_reverse, hpx_len, hpy_len] at hlen
  exact hlen.symm

end SimpleGraph

/-! ### Exact prime-power divisibility and nilpotency index -/

/-- Exact prime-power divisibility $p^a \parallel n$: $p$ is prime, $a \ge 1$, $p^a \mid n$,
and $p^{a+1} \nmid n$. -/
def ExactPrimePowDvd (p a n : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ a ∧ p ^ a ∣ n ∧ ¬ p ^ (a + 1) ∣ n

/-- Definitional expansion of `ExactPrimePowDvd`. -/
lemma exactPrimePowDvd_def (p a n : ℕ) :
    ExactPrimePowDvd p a n = (p.Prime ∧ 1 ≤ a ∧ p ^ a ∣ n ∧ ¬ p ^ (a + 1) ∣ n) := rfl

@[simp, grind =]
theorem exactPrimePowDvd_iff {p a n : ℕ} :
    ExactPrimePowDvd p a n ↔ p.Prime ∧ 1 ≤ a ∧ p ^ a ∣ n ∧ ¬ p ^ (a + 1) ∣ n := Iff.rfl

/-- Characterization of `ExactPrimePowDvd` via `Nat.factorization` when `n ≠ 0`. -/
theorem exactPrimePowDvd_iff_factorization {p a n : ℕ} (hn : n ≠ 0) :
    ExactPrimePowDvd p a n ↔ p.Prime ∧ 1 ≤ a ∧ n.factorization p = a := by
  simp only [exactPrimePowDvd_iff]
  constructor
  · rintro ⟨hp, ha, h1, h2⟩
    refine ⟨hp, ha, ?_⟩
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp h1
    have hlt : ¬ a + 1 ≤ n.factorization p := fun hc ↦
      h2 ((hp.pow_dvd_iff_le_factorization hn).mpr hc)
    omega
  · rintro ⟨hp, ha, rfl⟩
    refine ⟨hp, ha, (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl, fun hc ↦ ?_⟩
    have := (hp.pow_dvd_iff_le_factorization hn).mp hc
    omega

/-- Whenever every prime dividing `n > 0` divides `k`, some positive power `k ^ w` (`w ≥ 1`)
is divisible by `n`. -/
theorem exists_pow_dvd_of_forall_prime_dvd {n k : ℕ} (hn : 0 < n)
    (hk : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k) : ∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w := by
  refine ⟨max 1 n, le_max_left 1 n, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [zero_pow (by omega)]
    exact dvd_zero n
  · refine (Nat.dvd_iff_prime_pow_dvd_dvd (k ^ max 1 n) n).mpr ?_
    intro p e hp hpe
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    · have hpn : p ∣ n := (dvd_pow_self p he0).trans hpe
      have hpk : p ∣ k := hk p hp hpn
      have he_le : e ≤ max 1 n := by
        have he_fac : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpe
        exact he_fac.trans ((Nat.factorization_lt p hn.ne').le.trans (le_max_right 1 n))
      exact (pow_dvd_pow_of_dvd hpk e).trans (pow_dvd_pow k he_le)

/-- The least positive integer `w ≥ 1` such that `n ∣ k ^ w` (returning `0` if no such `w`
exists). -/
noncomputable def powNilIndex (n k : ℕ) : ℕ :=
  @dite ℕ (∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) (Classical.propDecidable _)
    (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Definitional expansion of `powNilIndex`. -/
lemma powNilIndex_def (n k : ℕ) :
    powNilIndex n k =
      @dite ℕ (∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) (Classical.propDecidable _)
        (fun h ↦ Nat.find h) (fun _ ↦ 0) := rfl

section PowNilIndexAPI

private lemma powNilIndex_spec {n k : ℕ} (h : ∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) :
    1 ≤ powNilIndex n k ∧ n ∣ k ^ powNilIndex n k := by
  have hdef : powNilIndex n k = Nat.find h := by
    rw [powNilIndex_def, dite_eq_left_of_eq_true (eq_true h)]
  rw [hdef]
  exact Nat.find_spec h

/-- `1 ≤ powNilIndex n k` whenever a positive power of `k` is divisible by `n`. -/
theorem powNilIndex_pos {n k : ℕ} (h : ∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) :
    1 ≤ powNilIndex n k :=
  (powNilIndex_spec h).1

/-- `n` divides `k ^ powNilIndex n k` whenever a positive power of `k` is divisible by `n`. -/
theorem dvd_pow_powNilIndex {n k : ℕ} (h : ∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) :
    n ∣ k ^ powNilIndex n k :=
  (powNilIndex_spec h).2

/-- Minimality of `powNilIndex n k`. -/
theorem powNilIndex_le {n k w : ℕ} (hw : 1 ≤ w) (hdvd : n ∣ k ^ w) :
    powNilIndex n k ≤ w := by
  have h : ∃ r : ℕ, 1 ≤ r ∧ n ∣ k ^ r := ⟨w, hw, hdvd⟩
  rw [powNilIndex_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' h ⟨hw, hdvd⟩

/-- For `1 < n`, `n` does not divide `k ^ (powNilIndex n k - 1)`. -/
theorem not_dvd_pow_sub_one_powNilIndex {n k : ℕ} (hn : 1 < n)
    (h : ∃ w : ℕ, 1 ≤ w ∧ n ∣ k ^ w) : ¬ n ∣ k ^ (powNilIndex n k - 1) := by
  have hpos := powNilIndex_pos h
  by_cases hw1 : powNilIndex n k = 1
  · rw [hw1, Nat.sub_self, pow_zero]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_one hn
  · have hspec : powNilIndex n k = Nat.find h := by
      rw [powNilIndex_def, dite_eq_left_of_eq_true (eq_true h)]
    rw [hspec]
    have hlt : Nat.find h - 1 < Nat.find h := by omega
    intro hdvd
    exact Nat.find_min h hlt ⟨by omega, hdvd⟩

/-- Characterization of `powNilIndex n k = w` for `1 < n` and `1 ≤ w`. -/
theorem powNilIndex_eq_iff {n k w : ℕ} (hn : 1 < n) (hw : 1 ≤ w) :
    powNilIndex n k = w ↔ n ∣ k ^ w ∧ ¬ n ∣ k ^ (w - 1) := by
  constructor
  · intro heq
    have h : ∃ r : ℕ, 1 ≤ r ∧ n ∣ k ^ r := by
      by_contra hno
      have h0 : powNilIndex n k = 0 := by
        rw [powNilIndex_def, dite_eq_right_of_eq_false (eq_false hno)]
      omega
    subst heq
    exact ⟨dvd_pow_powNilIndex h, not_dvd_pow_sub_one_powNilIndex hn h⟩
  · rintro ⟨hdvd, hndvd⟩
    apply le_antisymm (powNilIndex_le hw hdvd)
    by_contra hlt
    push Not at hlt
    have h1 : ∃ r : ℕ, 1 ≤ r ∧ n ∣ k ^ r := ⟨w, hw, hdvd⟩
    have hd1 := dvd_pow_powNilIndex h1
    exact hndvd (hd1.trans (pow_dvd_pow k (by omega : powNilIndex n k ≤ w - 1)))

/-- `powNilIndex n (Nat.gcd m n) = powNilIndex n m` whenever `1 < n`. -/
theorem powNilIndex_gcd_eq {m n : ℕ} (hn : 1 < n) :
    powNilIndex n (Nat.gcd m n) = powNilIndex n m := by
  have hex : (∃ w : ℕ, 1 ≤ w ∧ n ∣ (Nat.gcd m n) ^ w) ↔ ∃ w : ℕ, 1 ≤ w ∧ n ∣ m ^ w :=
    exists_congr fun w ↦ and_congr_right fun hw ↦ ZMod.dvd_gcd_pow_iff_dvd_pow hw
  by_cases h : ∃ w : ℕ, 1 ≤ w ∧ n ∣ m ^ w
  · have hk : ∃ w : ℕ, 1 ≤ w ∧ n ∣ (Nat.gcd m n) ^ w := hex.mpr h
    symm
    rw [powNilIndex_eq_iff hn (powNilIndex_pos hk)]
    have hpos := powNilIndex_pos hk
    refine ⟨(ZMod.dvd_gcd_pow_iff_dvd_pow hpos).mp (dvd_pow_powNilIndex hk), ?_⟩
    by_cases hw1 : powNilIndex n (Nat.gcd m n) = 1
    · rw [hw1, Nat.sub_self, pow_zero]
      exact Nat.not_dvd_of_pos_of_lt zero_lt_one hn
    · have hge1 : 1 ≤ powNilIndex n (Nat.gcd m n) - 1 := by omega
      rw [← ZMod.dvd_gcd_pow_iff_dvd_pow hge1]
      exact not_dvd_pow_sub_one_powNilIndex hn hk
  · have hk : ¬ ∃ w : ℕ, 1 ≤ w ∧ n ∣ (Nat.gcd m n) ^ w := mt hex.mp h
    rw [powNilIndex_def, dite_eq_right_of_eq_false (eq_false hk),
      powNilIndex_def, dite_eq_right_of_eq_false (eq_false h)]

end PowNilIndexAPI

/-! ### Root distances and $2w$ bound -/

namespace ZMod

open _root_.ZMod

/-- Connectedness of `m-G(ZMod n)` from the prime-divisor condition. -/
theorem connected_mGraph_of_forall_prime_dvd {m n : ℕ} [NeZero n]
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    (AddGroup.mGraph (ZMod n) m).Connected :=
  (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mpr
    (by simpa [Nat.card_zmod] using hprime)

/-- Iterating `m • ·` on `ZMod n` multiplies by `(m ^ r : ZMod n)`. -/
theorem nsmul_iterate_eq_pow_mul {n m r : ℕ} (x : ZMod n) :
    ((m • ·)^[r]) x = ((m ^ r : ℕ) : ZMod n) * x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, nsmul_eq_mul]
    push_cast
    ring

private lemma nsmul_iterate_eq_zero_iff_dvd {n m r : ℕ} [NeZero n] (a : ZMod n) :
    ((m • ·)^[r]) a = 0 ↔ n ∣ a.val * m ^ r := by
  rw [nsmul_iterate_eq_pow_mul, mul_comm, ← natCast_zmod_val a, ← Nat.cast_mul,
    natCast_eq_zero_iff]
  simp only [natCast_zmod_val]

private lemma orbitHit_eq_least_of_ne_zero {n m : ℕ} [NeZero n]
    (hreach : ∀ x : ZMod n, ∃ r : ℕ, ((m • ·)^[r]) x = 0) {a : ZMod n} (ha : a ≠ 0) {r : ℕ} :
    SimpleGraph.orbitHit (m • ·) 0 hreach a = r ↔
      1 ≤ r ∧ n ∣ a.val * m ^ r ∧ ∀ s : ℕ, 1 ≤ s → s < r → ¬ n ∣ a.val * m ^ s := by
  have hpos := SimpleGraph.orbitHit_pos_of_ne (m • ·) 0 hreach ha
  constructor
  · rintro rfl
    refine ⟨hpos, (nsmul_iterate_eq_zero_iff_dvd a).mp
      (SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach a), fun s _ hlt hdvd ↦ ?_⟩
    have hle :=
      SimpleGraph.orbitHit_min (m • ·) 0 hreach ((nsmul_iterate_eq_zero_iff_dvd a).mpr hdvd)
    omega
  · rintro ⟨hr, hdvd, hmin⟩
    apply le_antisymm
    · exact SimpleGraph.orbitHit_min (m • ·) 0 hreach ((nsmul_iterate_eq_zero_iff_dvd a).mpr hdvd)
    · by_contra hlt
      push Not at hlt
      exact hmin _ hpos hlt ((nsmul_iterate_eq_zero_iff_dvd a).mp
        (SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach a))

private lemma orbitHit_gcd_eq_orbitHit {n m : ℕ} [NeZero n]
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (a : ZMod n) :
    SimpleGraph.orbitHit (Nat.gcd m n • ·) 0
      (AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) (Nat.gcd m n)
        (fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp (Nat.card_zmod n ▸ hpn))
          (Nat.card_zmod n ▸ hpn))) a =
    SimpleGraph.orbitHit (m • ·) 0
      (AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
        (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))) a := by
  by_cases ha : a = 0
  · subst ha
    rw [(SimpleGraph.orbitHit_eq_zero_iff _ _ _).mpr rfl,
      (SimpleGraph.orbitHit_eq_zero_iff _ _ _).mpr rfl]
  · let hreach_k := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) (Nat.gcd m n)
      (fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp (Nat.card_zmod n ▸ hpn))
        (Nat.card_zmod n ▸ hpn))
    let hreach_m := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
      (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
    change SimpleGraph.orbitHit (Nat.gcd m n • ·) 0 hreach_k a =
      SimpleGraph.orbitHit (m • ·) 0 hreach_m a
    apply le_antisymm
    · refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
      have hpos := SimpleGraph.orbitHit_pos_of_ne (m • ·) 0 hreach_m ha
      rw [nsmul_iterate_eq_pow_mul, ← nsmul_eq_mul,
        pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero hpos a,
        nsmul_eq_mul, ← nsmul_iterate_eq_pow_mul]
      exact SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach_m a
    · refine SimpleGraph.orbitHit_min _ 0 hreach_m ?_
      have hpos := SimpleGraph.orbitHit_pos_of_ne (Nat.gcd m n • ·) 0 hreach_k ha
      rw [nsmul_iterate_eq_pow_mul, ← nsmul_eq_mul,
        ← pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero hpos a,
        nsmul_eq_mul, ← nsmul_iterate_eq_pow_mul]
      exact SimpleGraph.orbitHit_iterate_eq (Nat.gcd m n • ·) 0 hreach_k a

private lemma powNilIndex_eq_orbitHit_one {n m : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    powNilIndex n m =
      SimpleGraph.orbitHit (m • ·) (0 : ZMod n)
        (AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
          (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))) 1 := by
  have h1ne : (1 : ZMod n) ≠ 0 := fun h0 ↦ hn.ne' (ZMod.one_eq_zero_iff.mp h0)
  have h1val : (1 : ZMod n).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hreach := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
    (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
  symm
  rw [orbitHit_eq_least_of_ne_zero hreach h1ne]
  have hex := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hprime
  refine ⟨powNilIndex_pos hex, ?_, fun s hs hlt hdvd ↦ ?_⟩
  · rw [h1val, one_mul]
    exact dvd_pow_powNilIndex hex
  · rw [h1val, one_mul] at hdvd
    have hle := powNilIndex_le hs hdvd
    omega

/-- In a connected `m-G(ZMod n)` (`1 < n`), the graph distance from `a ≠ 0` to `0` in both
`m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)` equals the least `r ≥ 1` with `n ∣ a.val * m ^ r`, and
satisfies `r ≤ powNilIndex n (Nat.gcd m n)`. -/
theorem dist_mGraph_zero_eq_least {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) {a : ZMod n} (ha : a ≠ 0) {r : ℕ}
    (hr : 1 ≤ r ∧ n ∣ a.val * m ^ r ∧ ∀ s : ℕ, 1 ≤ s → s < r → ¬ n ∣ a.val * m ^ s) :
    (AddGroup.mGraph (ZMod n) m).dist a 0 = r ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).dist a 0 = r ∧
      r ≤ powNilIndex n (Nat.gcd m n) := by
  have hprime := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mp hconn
  rw [Nat.card_zmod] at hprime
  have hreach := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
    (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
  have hdist_m : (AddGroup.mGraph (ZMod n) m).dist a 0 =
      SimpleGraph.orbitHit (m • ·) 0 hreach a := by
    rw [AddGroup.mGraph_def]
    exact SimpleGraph.orbitGraph_dist_eq_orbitHit (m • ·) 0 hreach (smul_zero m) a
  have hhit_m : SimpleGraph.orbitHit (m • ·) 0 hreach a = r :=
    (orbitHit_eq_least_of_ne_zero hreach ha).mpr hr
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hreach_k := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n)
    (Nat.gcd m n) (fun p hp hpn ↦ hk_prime p hp (Nat.card_zmod n ▸ hpn))
  have hdist_k : (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).dist a 0 =
      SimpleGraph.orbitHit (Nat.gcd m n • ·) 0 hreach_k a := by
    rw [AddGroup.mGraph_def]
    exact SimpleGraph.orbitGraph_dist_eq_orbitHit (Nat.gcd m n • ·) 0 hreach_k (smul_zero _) a
  have hhit_k : SimpleGraph.orbitHit (Nat.gcd m n • ·) 0 hreach_k a = r := by
    rw [orbitHit_gcd_eq_orbitHit hprime a, hhit_m]
  have hle : r ≤ powNilIndex n (Nat.gcd m n) := by
    rw [← hhit_m, powNilIndex_gcd_eq hn, powNilIndex_eq_orbitHit_one hn hprime]
    refine SimpleGraph.orbitHit_min _ 0 hreach ?_
    have h1 := SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach (1 : ZMod n)
    rw [nsmul_iterate_eq_pow_mul, mul_one] at h1
    rw [nsmul_iterate_eq_pow_mul, h1, zero_mul]
  exact ⟨hdist_m.trans hhit_m, hdist_k.trans hhit_k, hle⟩

/-- In a connected `m-G(ZMod n)` (`1 < n`), both `1` and `((n - 1 : ℕ) : ZMod n)` have distance
`powNilIndex n (Nat.gcd m n)` to `0` in `m-G(ZMod n)` and in `gcd(m, n)-G(ZMod n)`. -/
theorem dist_mGraph_one_and_neg_one_zero {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) :
    (AddGroup.mGraph (ZMod n) m).dist 1 0 = powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) m).dist ((n - 1 : ℕ) : ZMod n) 0 =
        powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).dist 1 0 = powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).dist ((n - 1 : ℕ) : ZMod n) 0 =
        powNilIndex n (Nat.gcd m n) := by
  have hprime := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mp hconn
  rw [Nat.card_zmod] at hprime
  have hreach_m := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
    (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hreach_k := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n)
    (Nat.gcd m n) (fun p hp hpn ↦ hk_prime p hp (Nat.card_zmod n ▸ hpn))
  have h1 : SimpleGraph.orbitHit (m • ·) 0 hreach_m 1 = powNilIndex n (Nat.gcd m n) := by
    rw [powNilIndex_gcd_eq hn, powNilIndex_eq_orbitHit_one hn hprime]
  have hneg1_eq : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
    have : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
      rw [Nat.cast_sub (zero_lt_one.trans hn), Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  have hneg1 : SimpleGraph.orbitHit (m • ·) 0 hreach_m (-1) =
      SimpleGraph.orbitHit (m • ·) 0 hreach_m 1 := by
    apply le_antisymm
    · refine SimpleGraph.orbitHit_min _ 0 hreach_m ?_
      rw [nsmul_iterate_eq_pow_mul, mul_neg_one, neg_eq_zero]
      have hi := SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach_m 1
      rwa [nsmul_iterate_eq_pow_mul, mul_one] at hi
    · refine SimpleGraph.orbitHit_min _ 0 hreach_m ?_
      have hi := SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach_m (-1)
      rw [nsmul_iterate_eq_pow_mul, mul_neg_one, neg_eq_zero] at hi
      rwa [nsmul_iterate_eq_pow_mul, mul_one]
  simp only [AddGroup.mGraph_def]
  rw [SimpleGraph.orbitGraph_dist_eq_orbitHit (m • ·) 0 hreach_m (smul_zero _),
    SimpleGraph.orbitGraph_dist_eq_orbitHit (m • ·) 0 hreach_m (smul_zero _),
    SimpleGraph.orbitGraph_dist_eq_orbitHit (Nat.gcd m n • ·) 0 hreach_k (smul_zero _),
    SimpleGraph.orbitGraph_dist_eq_orbitHit (Nat.gcd m n • ·) 0 hreach_k (smul_zero _),
    hneg1_eq, orbitHit_gcd_eq_orbitHit hprime 1, orbitHit_gcd_eq_orbitHit hprime (-1),
    hneg1, h1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- When `1 < n`, `1 < m`, and `m-G(ZMod n)` is connected,
`diam(m-G(ZMod n)) = diam(gcd(m, n)-G(ZMod n)) ≤ 2 * powNilIndex n (Nat.gcd m n)`. -/
theorem diam_mGraph_le_two_mul_powNilIndex {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) :
    (AddGroup.mGraph (ZMod n) m).diam = (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam ∧
      (AddGroup.mGraph (ZMod n) m).diam ≤ 2 * powNilIndex n (Nat.gcd m n) := by
  have hcard : 1 < Nat.card (ZMod n) := by simpa [Nat.card_zmod] using hn
  obtain ⟨e⟩ := AddGroup.mGraph_iso_gcd_of_isAddCyclic (H := ZMod n) hcard hm hconn
  have heq : (AddGroup.mGraph (ZMod n) m).diam =
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam := by
    rw [Nat.card_zmod] at e
    exact SimpleGraph.Iso.diam_eq e.symm
  refine ⟨heq, ?_⟩
  have hprime := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mp hconn
  rw [Nat.card_zmod] at hprime
  have hreach := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) m
    (fun p hp hpn ↦ hprime p hp (Nat.card_zmod n ▸ hpn))
  obtain ⟨u, v, huv⟩ := (AddGroup.mGraph (ZMod n) m).exists_dist_eq_diam
  rw [← huv]
  have htri := hconn.dist_triangle (u := u) (v := 0) (w := v)
  have hle_zero : ∀ x : ZMod n,
      (AddGroup.mGraph (ZMod n) m).dist x 0 ≤ powNilIndex n (Nat.gcd m n) := by
    intro x
    rw [AddGroup.mGraph_def,
      SimpleGraph.orbitGraph_dist_eq_orbitHit (m • ·) 0 hreach (smul_zero _),
      powNilIndex_gcd_eq hn, powNilIndex_eq_orbitHit_one hn hprime]
    refine SimpleGraph.orbitHit_min _ 0 hreach ?_
    have h1 := SimpleGraph.orbitHit_iterate_eq (m • ·) 0 hreach 1
    rw [nsmul_iterate_eq_pow_mul, mul_one] at h1
    rw [nsmul_iterate_eq_pow_mul, h1, zero_mul]
  have hle_u := hle_zero u
  have hle_v := hle_zero v
  rw [_root_.SimpleGraph.dist_comm] at hle_v
  omega

/-- Star isomorphism for `m-G(ZMod n)` when `n ∣ m` (`1 < n`). -/
theorem mGraph_iso_completeBipartite_of_dvd {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hdvd : n ∣ m) :
    Nonempty (AddGroup.mGraph (ZMod n) m ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) := by
  have hm0 : (m : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff m n).mpr hdvd
  have heq : AddGroup.mGraph (ZMod n) m = _root_.SimpleGraph.starGraph 0 := by
    ext x y
    simp only [AddGroup.mGraph_adj, _root_.SimpleGraph.starGraph_adj, nsmul_eq_mul, hm0, zero_mul]
    tauto
  rw [heq]
  let e : ZMod n ≃ Fin 1 ⊕ Fin (n - 1) :=
    { toFun := fun x ↦ if hx : x.val = 0 then Sum.inl 0 else Sum.inr ⟨x.val - 1, by
        have := x.val_lt; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl _ => 0
        | Sum.inr i => ((i.1 + 1 : ℕ) : ZMod n)
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x.val = 0
        · rw [dite_eq_left_of_eq_true (eq_true hx)]
          exact (ZMod.val_eq_zero x).mp hx |>.symm
        · rw [dite_eq_right_of_eq_false (eq_false hx)]
          dsimp only
          have h1 : x.val - 1 + 1 = x.val := by omega
          rw [h1, ZMod.natCast_zmod_val]
      right_inv := fun s ↦ by
        rcases s with a | i
        · fin_cases a; simp
        · have hlt : i.1 + 1 < n := by omega
          have hval : (((i.1 + 1 : ℕ) : ZMod n)).val = i.1 + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hne : (((i.1 + 1 : ℕ) : ZMod n)).val ≠ 0 := by rw [hval]; omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hne)]
          congr 1
          ext
          exact show (((i.1 + 1 : ℕ) : ZMod n)).val - 1 = i.1 by omega }
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  simp only [_root_.SimpleGraph.starGraph_adj, completeBipartiteGraph_adj, e]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · simp [hx0, hy0]
  · simp [hx0, hy0, ZMod.val_eq_zero, ne_comm]
  · simp [hx0, hy0, ZMod.val_eq_zero]
  · simp [hx0, hy0, ZMod.val_eq_zero]

/-- Diameter equals `2 * w` whenever `2 * k ^ (w - 1) ≠ 0` in `ZMod n`. -/
theorem diam_mGraph_of_two_mul_pow_ne_zero {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m)
    (hne0 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) := by
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  set k := Nat.gcd m n
  set w := powNilIndex n k
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hreach_k := AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) k
    (fun p hp hpn ↦ hk_prime p hp (Nat.card_zmod n ▸ hpn))
  have hex_k := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hk_prime
  have hw_pos : 1 ≤ w := powNilIndex_pos hex_k
  have hndvd_w1 : ¬ n ∣ k ^ (w - 1) := not_dvd_pow_sub_one_powNilIndex hn hex_k
  have hw_1 : SimpleGraph.orbitHit (k • ·) 0 hreach_k 1 = w := by
    have hd := (dist_mGraph_one_and_neg_one_zero hn hconn).2.2.1
    rw [AddGroup.mGraph_def] at hd
    rwa [SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _)] at hd
  have hw_2 : SimpleGraph.orbitHit (k • ·) 0 hreach_k 2 = w := by
    apply le_antisymm
    · refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
      rw [nsmul_iterate_eq_pow_mul,
        (ZMod.natCast_eq_zero_iff (k ^ w) n).mpr (dvd_pow_powNilIndex hex_k), zero_mul]
    · by_contra hlt
      push Not at hlt
      have hspec := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach_k (2 : ZMod n)
      rw [nsmul_iterate_eq_pow_mul, Nat.cast_pow] at hspec
      have hmul : (2 : ZMod n) * (k : ZMod n) ^ (w - 1) = 0 := by
        set r := SimpleGraph.orbitHit (k • ·) 0 hreach_k (2 : ZMod n)
        have hr_le : r ≤ w - 1 := by omega
        have hpow : (k : ZMod n) ^ (w - 1) =
            (k : ZMod n) ^ (w - 1 - r) * (k : ZMod n) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hr_le]
        rw [hpow, mul_left_comm (2 : ZMod n), mul_comm (2 : ZMod n), hspec, mul_zero]
      exact hne0 hmul
  have h2ne0 : (2 : ZMod n) ≠ 0 := fun h0 ↦ hne0 (by rw [h0, zero_mul])
  have hpen : ((k • ·)^[w - 1]) (1 : ZMod n) ≠ ((k • ·)^[w - 1]) (2 : ZMod n) := by
    rw [nsmul_iterate_eq_pow_mul, nsmul_iterate_eq_pow_mul, mul_one]
    intro heq
    have hsub : ((k ^ (w - 1) : ℕ) : ZMod n) = 0 := by
      have h1 : ((k ^ (w - 1) : ℕ) : ZMod n) * 2 - ((k ^ (w - 1) : ℕ) : ZMod n) = 0 := by
        rw [← heq, sub_self]
      have h2 : ((k ^ (w - 1) : ℕ) : ZMod n) * 2 - ((k ^ (w - 1) : ℕ) : ZMod n) =
          ((k ^ (w - 1) : ℕ) : ZMod n) := by
        ring
      rwa [h2] at h1
    exact hndvd_w1 ((ZMod.natCast_eq_zero_iff (k ^ (w - 1)) n).mp hsub)
  have hdist12 : (AddGroup.mGraph (ZMod n) k).dist 1 2 = 2 * w := by
    have hpen' : ((k • ·)^[SimpleGraph.orbitHit (k • ·) 0 hreach_k 1 - 1]) (1 : ZMod n) ≠
        ((k • ·)^[SimpleGraph.orbitHit (k • ·) 0 hreach_k 2 - 1]) (2 : ZMod n) := by
      rwa [hw_1, hw_2]
    have h := SimpleGraph.orbitGraph_dist_eq_add_of_penultimate_ne (k • ·) 0 hreach_k
      (smul_zero k) h2ne0 hpen'
    rw [hw_1, hw_2] at h
    rw [AddGroup.mGraph_def]
    omega
  obtain ⟨heq_diam, hle⟩ := diam_mGraph_le_two_mul_powNilIndex hn hm hconn
  apply le_antisymm hle
  rw [heq_diam]
  have hconn_k := connected_mGraph_of_forall_prime_dvd hk_prime
  have hed_ne := (AddGroup.mGraph (ZMod n) k).connected_iff_ediam_ne_top.mp hconn_k
  exact hdist12 ▸ (AddGroup.mGraph (ZMod n) k).dist_le_diam hed_ne

/-- When `k ≠ n`, `powNilIndex n k ≥ 2`. -/
theorem powNilIndex_ge_two_of_gcd_ne {m n : ℕ} (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    2 ≤ powNilIndex n (Nat.gcd m n) := by
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hex := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hk_prime
  have hpos := powNilIndex_pos hex
  by_contra hlt
  have hw1 : powNilIndex n (Nat.gcd m n) = 1 := by omega
  have hd := dvd_pow_powNilIndex hex
  rw [hw1, pow_one] at hd
  exact hne (Nat.dvd_antisymm (Nat.gcd_dvd_right m n) hd)

end ZMod

end Papers.arxiv_2601_10830
