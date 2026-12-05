module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499, https://arxiv.org/abs/2606.01499. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.StretchedSuspensionLimits

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Stretched Suspension Chain Relations, Recurrence, Transitivity, and Restrictions

This module completes the formalization of Section 3 of Ethan Akin, *Realizing Arbitrary Depth*
(`arXiv:2606.01499`), establishing the exact repaired chain relation $\mathcal{C}(sf)(x, i)$
and pointwise recurrence characterizations, isolated points, transitivity transfer, and
closed invariant subspace restrictions.

## Main declarations

- `chainReaches_stretchedHomeo`: exact repaired chain relation $\mathcal{C}(sf)(x, i)$
  including the forward fiber segment (item (iii)).
- `isRecurrentPt_stretchedHomeo_iff`, `isNonwanderingPt_stretchedHomeo_iff`,
  `chainReaches_self_stretchedHomeo_iff`, `isChainRecurrentPt_stretchedHomeo_iff`,
  `recurrentSet_stretchedHomeo_eq_singleton`: pointwise recurrence equivalences and recurrent set
  reduction (item (iii)).
- `isOpen_singleton_stretchedSpace_iff`: isolated point characterization (item (v)).
- `isTopologicallyTransitive_stretchedHomeo`, `isChainTransitive_stretchedHomeo`: preservation of
  topological transitivity and chain transitivity (item (vi)).
- `isClosedInvariant_stretchedProj_preimage`, `stretchedRestrictEquiv`,
  `stretchedRestrictEquiv_conj`, `isClosedInvariant_stretchedProj_preimage_singleton`,
  `trivialStretchedEquivPreimage`, `trivialStretchedEquivPreimage_conj`: restriction to closed
  invariant subsets $A \ni e$ (item (vii)).

## Source correspondence

Corresponds to `Arbitrary_Depth-2026_rev.tex`:

- `theo2.01`(iii) (`eq2.05` repaired): `chainReaches_stretchedHomeo`,
  `isRecurrentPt_stretchedHomeo_iff`, `isNonwanderingPt_stretchedHomeo_iff`,
  `isChainRecurrentPt_stretchedHomeo_iff`.
- `theo2.01`(v): `isOpen_singleton_stretchedSpace_iff`.
- `theo2.01`(vi): `isTopologicallyTransitive_stretchedHomeo`, `isChainTransitive_stretchedHomeo`.
- `theo2.01`(vii): `isClosedInvariant_stretchedProj_preimage`, `stretchedRestrictEquiv`,
  `stretchedRestrictEquiv_conj`, `isClosedInvariant_stretchedProj_preimage_singleton`,
  `trivialStretchedEquivPreimage`, `trivialStretchedEquivPreimage_conj`.

## Formalization notes

In `Arbitrary_Depth-2026_rev.tex`, `eq2.05` (`theo2.01`(iii)) omits the forward fiber segment
$\{(x, j) \mid i < j \le k\}$ from $\mathcal{C}(sf)(x, i)$ when $x \in D_k$ and $i < k$;
`chainReaches_stretchedHomeo` proves the exact identity including this forward fiber segment.
-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Function
open scoped Topology OnePoint Uniformity Papers.arxiv_2606_01499

section ChainProperties

private lemma exists_pos_ball_subset_of_isClopen {X : Type*} [MetricSpace X] [CompactSpace X]
    {C : Set X} (hC : IsClopen C) :
    ∃ δ > 0, ∀ z ∈ C, ∀ w ∉ C, δ ≤ dist z w := by
  have hr : ∀ z : C, ∃ r > 0, Metric.ball z.1 r ⊆ C := fun z ↦
    Metric.isOpen_iff.mp hC.isOpen z.1 z.2
  choose r hr_pos hr_sub using hr
  obtain ⟨I, hI⟩ := hC.isClosed.isCompact.elim_finite_subcover
    (fun z : C ↦ Metric.ball z.1 (r z / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  by_cases hIne : I.Nonempty
  · refine ⟨I.inf' hIne (fun z ↦ r z / 2), ?_, fun z hz w hw ↦ ?_⟩
    · simp only [gt_iff_lt, Finset.lt_inf'_iff]
      intro z _; exact half_pos (hr_pos z)
    · have hzI := hI hz
      simp only [mem_iUnion, exists_prop] at hzI
      rcases hzI with ⟨u, huI, hzu⟩
      by_contra hlt
      have hlt' : dist z w < r u / 2 :=
        (not_le.mp hlt).trans_le (Finset.inf'_le (fun z ↦ r z / 2) huI)
      have hwu : dist w u.1 < r u := by
        calc
          dist w u.1 ≤ dist w z + dist z u.1 := dist_triangle w z u.1
          _ = dist z w + dist z u.1 := by rw [dist_comm w z]
          _ < r u / 2 + r u / 2 := add_lt_add hlt' hzu
          _ = r u := add_halves (r u)
      exact hw (hr_sub u hwu)
  · rw [Finset.not_nonempty_iff_eq_empty] at hIne
    refine ⟨1, one_pos, fun z hz _ _ ↦ ?_⟩
    exfalso
    have hzI := hI hz
    simp only [hIne, Finset.notMem_empty, mem_iUnion] at hzI
    rcases hzI with ⟨_, hmem, _⟩
    exact hmem

private lemma exists_tail_subset_ball {X : Type*} [MetricSpace X] [CompactSpace X] {e : X}
    (P : ClopenPartition e) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, P.tail M ⊆ Metric.ball e η := by
  let K : ℕ → Set X := fun N ↦ P.tail N \ Metric.ball e η
  have hKcl : ∀ N, IsClosed (K N) := fun N ↦
    (P.isClopen_tail N).isClosed.sdiff Metric.isOpen_ball
  have hKanti : Antitone K := fun m n hmn ↦
    sdiff_subset_sdiff_left (P.tail_antitone hmn)
  have hKempty : (⋂ N : ℕ, K N) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    by_cases hxe : x = e
    · subst hxe
      exact (hx 0).2 (by simpa using hη)
    · rcases P.exists_piece_of_ne hxe with ⟨k, hxk⟩
      have hge := P.ge_of_mem_tail_of_mem_piece (hx (k + 1)).1 hxk
      omega
  by_contra hnot
  push Not at hnot
  have hKne : ∀ N, (K N).Nonempty := fun N ↦ Set.not_subset.mp (hnot N)
  have hdir : Directed (· ⊇ ·) K := fun M N ↦
    ⟨max M N, hKanti (le_max_left M N), hKanti (le_max_right M N)⟩
  have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hKne
    (fun N ↦ (hKcl N).isCompact) hKcl
  rw [hKempty] at hne
  exact Set.not_nonempty_empty hne

private def EpsReach {Y : Type*} [MetricSpace Y] (g : Y → Y) (ε : ℝ) (a b : Y) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → Y,
    s 0 = a ∧ s (Fin.last n) = b ∧ ∀ i : Fin n, dist (g (s i.castSucc)) (s i.succ) < ε

private lemma epsReach_trans {Y : Type*} [MetricSpace Y] {g : Y → Y} {ε : ℝ} {a b c : Y}
    (hab : EpsReach g ε a b) (hbc : EpsReach g ε b c) : EpsReach g ε a c := by
  rcases hab with ⟨n₁, hn₁, s₁, hs₁0, hs₁n, hs₁step⟩
  rcases hbc with ⟨n₂, hn₂, s₂, hs₂0, hs₂n, hs₂step⟩
  let s : Fin (n₁ + n₂ + 1) → Y := fun j ↦
    if h : j.1 ≤ n₁ then s₁ ⟨j.1, Nat.lt_succ_of_le h⟩ else s₂ ⟨j.1 - n₁, by omega⟩
  refine ⟨n₁ + n₂, by omega, s, ?_, ?_, fun i ↦ ?_⟩
  · simp [s, hs₁0]
  · simp only [s, Fin.val_last, dite_eq_right (by omega : ¬ n₁ + n₂ ≤ n₁)]
    convert hs₂n using 2; ext; simp
  · by_cases hi : i.1 < n₁
    · have hc : s i.castSucc = s₁ ⟨i.1, by omega⟩ := by
        simp only [s, Fin.val_castSucc]; exact dite_eq_left (Nat.le_of_lt hi)
      have hs : s i.succ = s₁ ⟨i.1 + 1, by omega⟩ := by
        simp only [s, Fin.val_succ]; exact dite_eq_left hi
      rw [hc, hs]; exact hs₁step ⟨i.1, hi⟩
    · have hc : s i.castSucc = s₂ ⟨i.1 - n₁, by omega⟩ := by
        by_cases heq : i.1 = n₁
        · have h1 : (⟨i.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (n₁ + 1)) = Fin.last n₁ :=
            Fin.ext (by simp [heq])
          have h2 : (⟨i.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = 0 := Fin.ext (by simp; omega)
          simp only [s, Fin.val_castSucc, dite_eq_left (by omega : i.1 ≤ n₁), h1, hs₁n, h2, hs₂0]
        · simp only [s, Fin.val_castSucc]; exact dite_eq_right (by omega)
      have hs : s i.succ = s₂ ⟨i.1 - n₁ + 1, by omega⟩ := by
        simp only [s, Fin.val_succ, dite_eq_right (by omega : ¬ i.1 + 1 ≤ n₁)]
        congr 1; ext; dsimp; omega
      rw [hc, hs]; exact hs₂step ⟨i.1 - n₁, by omega⟩

private lemma epsReach_of_dist {Y : Type*} [MetricSpace Y] {g : Y → Y} {ε : ℝ} {a b : Y}
    (h : dist (g a) b < ε) : EpsReach g ε a b := by
  refine ⟨1, le_rfl, ![a, b], rfl, rfl, fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0]
  simpa using h

private lemma epsReach_of_iterate {Y : Type*} [MetricSpace Y] {g : Y → Y} {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {a b : Y} (hab : g^[n] a = b) : EpsReach g ε a b := by
  refine ⟨n, hn, fun j ↦ g^[j.1] a, rfl, by simpa using hab, fun i ↦ ?_⟩
  dsimp only
  rw [Fin.val_castSucc, Fin.val_succ, ← Function.iterate_succ_apply' g i.1 a, dist_self]
  exact hε

private lemma epsReach_e_coe {X : Type*} [MetricSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e)
    (P : ClopenPartition e) {ε : ℝ} (hε : 0 < ε) (a b : ℤ) :
    EpsReach (stretchedHomeo f he P) ε
      ⟨(e, (a : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
      ⟨(e, (b : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := max M0 (max a.natAbs b.natAbs + 1)
  have hM_dist : 1 / ((M : ℝ) + 2) < ε := by
    have hM0_le : (M0 : ℝ) ≤ M := by exact_mod_cast le_max_left M0 _
    have hpos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < ε * (M0 : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM0
    nlinarith
  let sf := stretchedHomeo f he P
  let pA : StretchedSpace P := ⟨(e, (a : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
  let pM : StretchedSpace P := ⟨(e, ((M : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
  let pN : StretchedSpace P :=
    ⟨(e, ((-((M : ℤ) + 1) : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
  let pB : StretchedSpace P := ⟨(e, (b : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
  have h1 : EpsReach sf ε pA pM := by
    refine epsReach_of_iterate hε (n := ((M : ℤ) - a).toNat) (by omega) (Subtype.ext ?_)
    rw [stretchedHomeo_iterate_eq_fst, zStarShift_iterate_coe]
    have hm_eq : a + (((M : ℤ) - a).toNat : ℤ) = (M : ℤ) := by omega
    rw [hm_eq]
  have h2 : EpsReach sf ε pM pN := by
    refine epsReach_of_dist ?_
    have hsf : (sf pM).1 = (e, (((M : ℤ) + 1 : ℤ) : OnePoint ℤ)) :=
      stretchedHomeo_apply_eq_fst f he P ((M : ℤ) : OnePoint ℤ)
    change max (dist (sf pM).1.1 pN.1.1) (dist (sf pM).1.2 pN.1.2) < ε
    rw [hsf]
    refine max_lt (by simpa [pN] using hε) ?_
    change zStarDist (((M : ℤ) + 1 : ℤ) : OnePoint ℤ) ((-((M : ℤ) + 1) : ℤ) : OnePoint ℤ) < ε
    rw [zStarDist_def, ite_eq_right (by simp only [OnePoint.coe_eq_coe]; omega),
      zStarWeight_coe, zStarWeight_coe]
    have hpos_r : (0 : ℝ) ≤ (((M : ℤ) + 1 : ℤ) : ℝ) := by positivity
    rw [Int.cast_neg, abs_neg, abs_of_nonneg hpos_r, max_self]
    push_cast
    simpa [show (M : ℝ) + 1 + 1 = (M : ℝ) + 2 by ring] using hM_dist
  have h3 : EpsReach sf ε pN pB := by
    refine epsReach_of_iterate hε (n := (b - (-((M : ℤ) + 1))).toNat) (by omega) (Subtype.ext ?_)
    rw [stretchedHomeo_iterate_eq_fst, zStarShift_iterate_coe]
    have hb_eq : (-((M : ℤ) + 1)) + ((b - (-((M : ℤ) + 1))).toNat : ℤ) = b := by omega
    rw [hb_eq]
  exact epsReach_trans (epsReach_trans h1 h2) h3

private lemma epsReach_step_to_zero {X : Type*} [MetricSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {ε : ℝ} (hε : 0 < ε) (u v : X) (a : ℤ)
    (hua : (u, (a : OnePoint ℤ)) ∈ stretchedSet P) (hdist : dist (f u) v < ε) :
    EpsReach (stretchedHomeo f he P) ε
      ⟨(u, (a : OnePoint ℤ)), hua⟩
      ⟨(v, ((0 : ℤ) : OnePoint ℤ)),
        by
          by_cases hv : v = e
          · exact mem_stretchedSet_of_eq_fst P v _ hv
          · rcases P.exists_piece_of_ne hv with ⟨ℓ, hvℓ⟩
            exact mem_stretchedSet_of_mem_piece P hvℓ (by omega) (by omega)⟩ := by
  let sf := stretchedHomeo f he P
  let pV0 : StretchedSpace P := ⟨(v, ((0 : ℤ) : OnePoint ℤ)), by
    by_cases hv : v = e
    · exact mem_stretchedSet_of_eq_fst P v _ hv
    · rcases P.exists_piece_of_ne hv with ⟨ℓ, hvℓ⟩
      exact mem_stretchedSet_of_mem_piece P hvℓ (by omega) (by omega)⟩
  by_cases hue : u = e
  · subst hue
    let pEneg : StretchedSpace P :=
      ⟨(u, ((-1 : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P u _ rfl⟩
    have h1 := epsReach_e_coe f he P hε a (-1)
    have h2 : EpsReach sf ε pEneg pV0 := by
      refine epsReach_of_dist ?_
      have hsf : (sf pEneg).1 = (u, ((0 : ℤ) : OnePoint ℤ)) :=
        stretchedHomeo_apply_eq_fst f he P ((-1 : ℤ) : OnePoint ℤ)
      change max (dist (sf pEneg).1.1 pV0.1.1) (dist (sf pEneg).1.2 pV0.1.2) < ε
      rw [hsf]
      refine max_lt (by simpa [he] using hdist) ?_
      change zStarDist ((0 : ℤ) : OnePoint ℤ) ((0 : ℤ) : OnePoint ℤ) < ε
      simpa using hε
    exact epsReach_trans h1 h2
  · rcases P.exists_piece_of_ne hue with ⟨k, huk⟩
    rcases (mem_stretchedSet_coe_iff_of_mem_piece P huk a).mp hua with ⟨ha1, ha2⟩
    have hfu_ne : f u ≠ e := fun hfe ↦ hue (f.injective (hfe.trans he.symm))
    rcases P.exists_piece_of_ne hfu_ne with ⟨ℓ, hfuℓ⟩
    rcases stretchedHomeo_iterate_jump_one f he P huk hfuℓ ha1 ha2 (j := (-1 : ℤ))
        (by omega) (by omega) hua with ⟨n, hn, hn_eq⟩
    let pFneg : StretchedSpace P := ⟨(f u, ((-1 : ℤ) : OnePoint ℤ)),
      mem_stretchedSet_of_mem_piece P hfuℓ (by omega) (by omega)⟩
    have h1 : EpsReach sf ε ⟨(u, (a : OnePoint ℤ)), hua⟩ pFneg :=
      epsReach_of_iterate hε hn (Subtype.ext hn_eq)
    have h2 : EpsReach sf ε pFneg pV0 := by
      refine epsReach_of_dist ?_
      have hsf : (sf pFneg).1 = (f u, ((0 : ℤ) : OnePoint ℤ)) :=
        stretchedHomeo_apply_lt f he P hfuℓ (by omega) (by omega)
      change max (dist (sf pFneg).1.1 pV0.1.1) (dist (sf pFneg).1.2 pV0.1.2) < ε
      rw [hsf]
      refine max_lt hdist ?_
      change zStarDist ((0 : ℤ) : OnePoint ℤ) ((0 : ℤ) : OnePoint ℤ) < ε
      simpa using hε
    exact epsReach_trans h1 h2

private lemma chainReaches_stretchedHomeo_of_chainReaches {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e)
    (P : ClopenPartition e) {x : X} {i : ℤ}
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P) (q : StretchedSpace P)
    (hcr : ChainReaches f x q.1.1) :
    ChainReaches (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ q := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let sf := stretchedHomeo f he P
  let p : StretchedSpace P := ⟨(x, (i : OnePoint ℤ)), hmem⟩
  suffices hcoe : ∀ (y : X) (j : ℤ) (hyj : (y, (j : OnePoint ℤ)) ∈ stretchedSet P),
      ChainReaches f x y → ChainReaches sf p ⟨(y, (j : OnePoint ℤ)), hyj⟩ by
    rcases eq_or_ne q.1.2 ∞ with hinf | hne
    · have hqmem : (q.1.1, (∞ : OnePoint ℤ)) ∈ stretchedSet P := by
        have hq2' := q.2
        rwa [← hinf]
      have hqe : q.1.1 = e := eq_of_mem_stretchedSet_infty hqmem
      have hqbase : q = stretchedBase P := Subtype.ext (Prod.ext hqe hinf)
      subst hqbase
      rw [chainReaches_iff_metric]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      have hM_dist : 1 / ((M : ℝ) + 2) < ε := by
        have hpos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < ε * (M : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM
        nlinarith
      have hcr_eM := hcoe e M (mem_stretchedSet_of_eq_fst P e _ rfl) (by simpa using hcr)
      rw [chainReaches_iff_metric] at hcr_eM
      rcases hcr_eM ε hε with ⟨n, hn, s, hs0, hsn, hsstep⟩
      let s' : Fin (n + 2) → StretchedSpace P := fun t ↦
        if h : t.1 ≤ n then s ⟨t.1, Nat.lt_succ_of_le h⟩ else stretchedBase P
      refine ⟨n + 1, by omega, s', ?_, ?_, fun t ↦ ?_⟩
      · exact (dite_eq_left (Nat.zero_le n)).trans hs0
      · simp [s']
      · by_cases ht : t.1 < n
        · have hc : s' t.castSucc = s ⟨t.1, by omega⟩ := by
            simp only [s', Fin.val_castSucc]; exact dite_eq_left (Nat.le_of_lt ht)
          have hs : s' t.succ = s ⟨t.1 + 1, by omega⟩ := by
            simp only [s', Fin.val_succ]; exact dite_eq_left ht
          rw [hc, hs]; exact hsstep ⟨t.1, ht⟩
        · have ht_eq : t.1 = n := by omega
          have hc : s' t.castSucc = s (Fin.last n) := by
            simp only [s', Fin.val_castSucc, ht_eq, dite_eq_left le_rfl]
            rfl
          have hs : s' t.succ = stretchedBase P := by
            simp only [s', Fin.val_succ, ht_eq, dite_eq_right (by omega : ¬ n + 1 ≤ n)]
          rw [hc, hs, hsn]
          have hsf : (sf ⟨(e, ((M : ℤ) : OnePoint ℤ)),
              mem_stretchedSet_of_eq_fst P e _ rfl⟩).1 =
              (e, (((M : ℤ) + 1 : ℤ) : OnePoint ℤ)) :=
            stretchedHomeo_apply_eq_fst f he P ((M : ℤ) : OnePoint ℤ)
          change max (dist (sf _).1.1 (stretchedBase P).1.1)
            (dist (sf _).1.2 (stretchedBase P).1.2) < ε
          rw [hsf, stretchedBase_val]
          refine max_lt (by simpa using hε) ?_
          change zStarDist (((M : ℤ) + 1 : ℤ) : OnePoint ℤ) ∞ < ε
          rw [zStarDist_comm, zStarDist_infty_coe,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((M : ℤ) + 1 : ℤ) : ℝ))]
          push_cast
          simpa [show (M : ℝ) + 1 + 1 = (M : ℝ) + 2 by ring] using hM_dist
    · rcases OnePoint.ne_infty_iff_exists.mp hne with ⟨j, hj⟩
      have hqj_mem : (q.1.1, (j : OnePoint ℤ)) ∈ stretchedSet P := by
        have hq2' := q.2
        rwa [hj]
      have hqeq : q = ⟨(q.1.1, (j : OnePoint ℤ)), hqj_mem⟩ := Subtype.ext (Prod.ext rfl hj.symm)
      rw [hqeq]
      exact hcoe q.1.1 j hqj_mem hcr
  · intro y j hyj hxy
    rw [chainReaches_iff_metric]
    intro ε hε
    have hδ₁ : ∃ δ₁ > 0, (y = e → Metric.ball e δ₁ ⊆ P.tail j.natAbs) ∧
        (∀ ℓ, y ∈ P.piece ℓ → Metric.ball y δ₁ ⊆ P.piece ℓ) := by
      by_cases hye : y = e
      · rcases Metric.isOpen_iff.mp (P.isClopen_tail j.natAbs).isOpen e (P.mem_tail_self j.natAbs)
          with ⟨δ₁, hδ₁_pos, hball⟩
        refine ⟨δ₁, hδ₁_pos, fun _ ↦ hball, fun ℓ hyℓ ↦ ?_⟩
        exact False.elim (P.ne_of_mem_piece hyℓ hye)
      · rcases P.exists_piece_of_ne hye with ⟨ℓ, hyℓ⟩
        rcases Metric.isOpen_iff.mp (P.isClopen_piece ℓ).isOpen y hyℓ with ⟨δ₁, hδ₁_pos, hball⟩
        refine ⟨δ₁, hδ₁_pos, fun hy' ↦ False.elim (hye hy'), fun ℓ' hyℓ' ↦ ?_⟩
        rw [P.eq_of_mem_piece hyℓ' hyℓ]
        exact hball
    rcases hδ₁ with ⟨δ₁, hδ₁_pos, hball_e, hball_piece⟩
    let δ : ℝ := min ε δ₁
    have hδ_pos : 0 < δ := lt_min hε hδ₁_pos
    rcases (chainReaches_iff_metric f x y).mp hxy δ hδ_pos with ⟨m, hm, xs, hxs0, hxsm, hxsstep⟩
    have hprefix : ∀ (t : ℕ) (ht : t < m),
        EpsReach sf ε p ⟨(xs ⟨t, Nat.lt_succ_of_lt ht⟩, ((0 : ℤ) : OnePoint ℤ)),
          by
            by_cases hte : xs ⟨t, Nat.lt_succ_of_lt ht⟩ = e
            · exact mem_stretchedSet_of_eq_fst P _ _ hte
            · rcases P.exists_piece_of_ne hte with ⟨ℓt, hℓt⟩
              exact mem_stretchedSet_of_mem_piece P hℓt (by omega) (by omega)⟩ ∨
          t = 0 := by
      intro t
      induction t with
      | zero => intro _; exact Or.inr rfl
      | succ t ih =>
        intro ht
        refine Or.inl ?_
        have hstep_t := hxsstep ⟨t, by omega⟩
        have hdist_ε : dist (f (xs ⟨t, by omega⟩)) (xs ⟨t + 1, by omega⟩) < ε :=
          hstep_t.trans_le (min_le_left _ _)
        rcases ih (by omega) with hprev | ht0
        · have hua_t : (xs ⟨t, by omega⟩, ((0 : ℤ) : OnePoint ℤ)) ∈ stretchedSet P := by
            by_cases hte : xs ⟨t, by omega⟩ = e
            · exact mem_stretchedSet_of_eq_fst P _ _ hte
            · rcases P.exists_piece_of_ne hte with ⟨ℓt, hℓt⟩
              exact mem_stretchedSet_of_mem_piece P hℓt (by omega) (by omega)
          have hstep0 := epsReach_step_to_zero f he P hε
            (xs ⟨t, by omega⟩) (xs ⟨t + 1, by omega⟩) 0 hua_t hdist_ε
          exact epsReach_trans hprev hstep0
        · subst ht0
          have hxs0' : xs ⟨0, by omega⟩ = x := hxs0
          exact epsReach_step_to_zero f he P hε x (xs ⟨1, by omega⟩) i hmem
            (hxs0' ▸ hdist_ε)
    have hfinal : ∀ (u : X) (a : ℤ) (hua : (u, (a : OnePoint ℤ)) ∈ stretchedSet P),
        dist (f u) y < δ →
          EpsReach sf ε ⟨(u, (a : OnePoint ℤ)), hua⟩ ⟨(y, (j : OnePoint ℤ)), hyj⟩ := by
      intro u a hua hduy
      have hduy_ε : dist (f u) y < ε := hduy.trans_le (min_le_left _ _)
      have hduy_δ₁ : dist (f u) y < δ₁ := hduy.trans_le (min_le_right _ _)
      by_cases hue : u = e
      · have hy_ball : y ∈ Metric.ball e δ₁ := by
          rw [Metric.mem_ball, dist_comm, ← he, ← hue]
          exact hduy_δ₁
        by_cases hye : y = e
        · have h1 := epsReach_e_coe f he P hε a j
          have hsrc : (⟨(u, (a : OnePoint ℤ)), hua⟩ : StretchedSpace P) =
              ⟨(e, (a : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
            Subtype.ext (Prod.ext hue rfl)
          have hdst : (⟨(y, (j : OnePoint ℤ)), hyj⟩ : StretchedSpace P) =
              ⟨(e, (j : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
            Subtype.ext (Prod.ext hye rfl)
          rwa [hsrc, hdst]
        · rcases P.exists_piece_of_ne hye with ⟨ℓ, hyℓ⟩
          exfalso
          exact P.notMem_piece ℓ (hball_piece ℓ hyℓ (Metric.mem_ball_comm.mp hy_ball))
      · rcases P.exists_piece_of_ne hue with ⟨ku, huku⟩
        rcases (mem_stretchedSet_coe_iff_of_mem_piece P huku a).mp hua with ⟨ha1, ha2⟩
        have hfu_ne : f u ≠ e := fun hfe ↦ hue (f.injective (hfe.trans he.symm))
        rcases P.exists_piece_of_ne hfu_ne with ⟨ℓf, hfuℓf⟩
        have hj_range : -((ℓf : ℤ) + 1) ≤ j ∧ j ≤ (ℓf : ℤ) + 1 := by
          by_cases hye : y = e
          · have hmem_tail : f u ∈ P.tail j.natAbs :=
              hball_e hye (Metric.mem_ball.mpr (hye ▸ hduy_δ₁))
            have hle := P.ge_of_mem_tail_of_mem_piece hmem_tail hfuℓf
            omega
          · rcases P.exists_piece_of_ne hye with ⟨ℓy, hyℓy⟩
            have hfu_in : f u ∈ P.piece ℓy :=
              hball_piece ℓy hyℓy (Metric.mem_ball.mpr hduy_δ₁)
            have hℓ_eq : ℓf = ℓy := P.eq_of_mem_piece hfuℓf hfu_in
            subst hℓ_eq
            exact (mem_stretchedSet_coe_iff_of_mem_piece P hyℓy j).mp hyj
        by_cases hj_bot : j = -((ℓf : ℤ) + 1)
        · let pTop : StretchedSpace P := ⟨(u, (((ku : ℤ) + 1 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P huku (by omega) le_rfl⟩
          have hlast : EpsReach sf ε pTop ⟨(y, (j : OnePoint ℤ)), hyj⟩ := by
            refine epsReach_of_dist ?_
            have hsf : (sf pTop).1 = (f u, ((-((ℓf : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
              stretchedHomeo_apply_top f he P huku hfuℓf
            change max (dist (sf pTop).1.1 y) (dist (sf pTop).1.2 (j : OnePoint ℤ)) < ε
            rw [hsf, hj_bot]
            exact max_lt hduy_ε (by simpa using hε)
          by_cases ha_lt : a < (ku : ℤ) + 1
          · have htoTop : EpsReach sf ε ⟨(u, (a : OnePoint ℤ)), hua⟩ pTop := by
              refine epsReach_of_iterate hε (n := ((ku : ℤ) + 1 - a).toNat) (by omega)
                (Subtype.ext ?_)
              rw [stretchedHomeo_iterate_within_fiber f he P huku ha1 _ (by omega) hua]
              have hk_eq : a + (((ku : ℤ) + 1 - a).toNat : ℤ) = (ku : ℤ) + 1 := by omega
              rw [hk_eq]
            exact epsReach_trans htoTop hlast
          · have ha_eq : a = (ku : ℤ) + 1 := by omega
            have hsrc : (⟨(u, (a : OnePoint ℤ)), hua⟩ : StretchedSpace P) = pTop :=
              Subtype.ext (Prod.ext rfl (congrArg (fun z : ℤ ↦ (z : OnePoint ℤ)) ha_eq))
            rwa [hsrc]
        · have hj_gt : -((ℓf : ℤ) + 1) < j := lt_of_le_of_ne hj_range.1 (Ne.symm hj_bot)
          rcases stretchedHomeo_iterate_jump_one f he P huku hfuℓf ha1 ha2 (j := j - 1)
              (by omega) (by omega) hua with ⟨n₁, hn₁, hn₁_eq⟩
          let pPre : StretchedSpace P := ⟨(f u, ((j - 1 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hfuℓf (by omega) (by omega)⟩
          have h1 : EpsReach sf ε ⟨(u, (a : OnePoint ℤ)), hua⟩ pPre :=
            epsReach_of_iterate hε hn₁ (Subtype.ext hn₁_eq)
          have h2 : EpsReach sf ε pPre ⟨(y, (j : OnePoint ℤ)), hyj⟩ := by
            refine epsReach_of_dist ?_
            have hsf : (sf pPre).1 = (f u, (j : OnePoint ℤ)) := by
              have hlt := stretchedHomeo_apply_lt f he P hfuℓf
                (by omega : -((ℓf : ℤ) + 1) ≤ j - 1) (by omega : j - 1 < (ℓf : ℤ) + 1)
              rwa [sub_add_cancel] at hlt
            change max (dist (sf pPre).1.1 y) (dist (sf pPre).1.2 (j : OnePoint ℤ)) < ε
            rw [hsf]
            exact max_lt hduy_ε (by simpa using hε)
          exact epsReach_trans h1 h2
    have hlast_step : dist (f (xs ⟨m - 1, by omega⟩)) y < δ := by
      have hst := hxsstep ⟨m - 1, by omega⟩
      have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
      rw [hsucc, hxsm] at hst
      exact hst
    rcases hprefix (m - 1) (by omega) with hpre | hm1
    · exact epsReach_trans hpre (hfinal _ 0 _ hlast_step)
    · have hm_eq : m = 1 := by omega
      have hx_eq : xs ⟨m - 1, by omega⟩ = x := by
        simpa [hm1] using hxs0
      exact hfinal x i hmem (hx_eq ▸ hlast_step)

private def IsFibStep {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)
    {n : ℕ} (s : Fin (n + 1) → StretchedSpace P) (t : Fin n) : Prop :=
  ∃ (ℓ : ℕ) (m : ℤ), (s t.castSucc).1 = ((s t.castSucc).1.1, (m : OnePoint ℤ)) ∧
    (s t.castSucc).1.1 ∈ P.piece ℓ ∧ m < (ℓ : ℤ) + 1

private lemma fib_chain_walk {X : Type*} [MetricSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e)
    (P : ClopenPartition e) {M : ℕ} {δ_pieces ε' : ℝ}
    (hδ_pieces_sep : ∀ m < M, ∀ z ∈ P.piece m, ∀ w ∉ P.piece m, δ_pieces ≤ dist z w)
    (hε_pieces : ε' ≤ δ_pieces) (hε_z : ε' ≤ 1 / ((M : ℝ) + 2))
    {n : ℕ} {s : Fin (n + 1) → StretchedSpace P}
    (hsstep : ∀ t : Fin n, dist (stretchedHomeo f he P (s t.castSucc)) (s t.succ) < ε')
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ n)
    (hfib : ∀ t : ℕ, a ≤ t → (ht : t < b) → IsFibStep P s ⟨t, ht.trans_le hb⟩)
    {k₀ : ℕ} (hk₀_lt : k₀ < M) {ma : ℤ}
    (hak₀ : (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1 ∈ P.piece k₀)
    (hma1 : -((k₀ : ℤ) + 1) ≤ ma) (hma2 : ma ≤ (k₀ : ℤ) + 1)
    (hma_coe : (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.2 = (ma : OnePoint ℤ)) :
    ∀ t : ℕ, a ≤ t → (ht : t ≤ b) →
      (s ⟨t, Nat.lt_succ_of_le (ht.trans hb)⟩).1.1 ∈ P.piece k₀ ∧
      (s ⟨t, Nat.lt_succ_of_le (ht.trans hb)⟩).1.2 =
        ((ma + ((t - a : ℕ) : ℤ) : ℤ) : OnePoint ℤ) ∧
      -((k₀ : ℤ) + 1) ≤ ma + ((t - a : ℕ) : ℤ) ∧
      ma + ((t - a : ℕ) : ℤ) ≤ (k₀ : ℤ) + 1 := by
  let sf := stretchedHomeo f he P
  intro t hta htb
  induction t with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨hak₀, by simpa using hma_coe, by omega, by omega⟩
  | succ t ih =>
    rcases eq_or_lt_of_le hta with h_eq | h_lt
    · have ha_eq : a = t + 1 := h_eq
      subst ha_eq
      refine ⟨hak₀, by simpa using hma_coe, by omega, by omega⟩
    · obtain ⟨htk₀, ht_coe, ht1, ht2⟩ := ih (by omega) (by omega)
      obtain ⟨ℓt, mt, hst_eq, hst_piece, hmt_lt⟩ := hfib t (by omega) (by omega)
      obtain rfl := P.eq_of_mem_piece hst_piece htk₀
      have hmt_eq : mt = ma + ((t - a : ℕ) : ℤ) := by
        have h2 := congrArg Prod.snd hst_eq
        change (s ⟨t, Nat.lt_succ_of_le (by omega)⟩).1.2 = (mt : OnePoint ℤ) at h2
        rw [ht_coe, OnePoint.coe_eq_coe] at h2
        exact h2.symm
      subst hmt_eq
      have hsf_t : (sf (s ⟨t, by omega⟩)).1 =
          ((s ⟨t, by omega⟩).1.1, ((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : OnePoint ℤ)) := by
        have hsub : s ⟨t, by omega⟩ = ⟨((s ⟨t, by omega⟩).1.1,
            ((ma + ((t - a : ℕ) : ℤ) : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P htk₀ ht1 ht2⟩ :=
          Subtype.ext (Prod.ext rfl ht_coe)
        exact (congrArg (fun u ↦ (sf u).1) hsub).trans
          (stretchedHomeo_apply_lt f he P htk₀ ht1 hmt_lt)
      have hst_dist := hsstep ⟨t, by omega⟩
      have hdist_x : dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1 < δ_pieces := by
        calc
          dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1
            = dist (sf (s ⟨t, by omega⟩)).1.1 (s ⟨t + 1, by omega⟩).1.1 := by rw [hsf_t]
          _ ≤ dist (sf (s ⟨t, by omega⟩)) (s ⟨t + 1, by omega⟩) := le_max_left _ _
          _ < ε' := hst_dist
          _ ≤ δ_pieces := hε_pieces
      have hsucc_piece : (s ⟨t + 1, by omega⟩).1.1 ∈ P.piece ℓt := by
        by_contra hnot
        exact absurd hdist_x (not_lt.mpr (hδ_pieces_sep ℓt hk₀_lt _ htk₀ _ hnot))
      have hdist_z : zStarDist ((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : OnePoint ℤ)
          (s ⟨t + 1, by omega⟩).1.2 < 1 / ((M : ℝ) + 2) := by
        calc
          zStarDist ((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : OnePoint ℤ)
              (s ⟨t + 1, by omega⟩).1.2
            = zStarDist (sf (s ⟨t, by omega⟩)).1.2 (s ⟨t + 1, by omega⟩).1.2 := by rw [hsf_t]
          _ ≤ dist (sf (s ⟨t, by omega⟩)) (s ⟨t + 1, by omega⟩) := le_max_right _ _
          _ < ε' := hst_dist
          _ ≤ 1 / ((M : ℝ) + 2) := hε_z
      have hsucc_coe : (s ⟨t + 1, by omega⟩).1.2 =
          ((ma + ((t + 1 - a : ℕ) : ℤ) : ℤ) : OnePoint ℤ) := by
        by_contra hneq
        have hneq' : ((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : OnePoint ℤ) ≠
            (s ⟨t + 1, by omega⟩).1.2 := by
          intro h; apply hneq; rw [← h]; congr 1; omega
        rw [zStarDist_def, ite_eq_right hneq'] at hdist_z
        have hw_ge : 1 / ((M : ℝ) + 2) ≤
            zStarWeight ((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : OnePoint ℤ) := by
          rw [zStarWeight_coe]
          have h_abs_le : |ma + ((t - a : ℕ) : ℤ) + 1| ≤ (M : ℤ) :=
            abs_le.mpr ⟨by omega, by omega⟩
          have habs_r : |(((ma + ((t - a : ℕ) : ℤ) + 1 : ℤ) : ℝ))| + 1 ≤ (M : ℝ) + 2 := by
            rw [← Int.cast_abs]
            exact_mod_cast (by linarith : |ma + ((t - a : ℕ) : ℤ) + 1| + 1 ≤ (M : ℤ) + 2)
          exact one_div_le_one_div_of_le (by positivity) habs_r
        exact not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hdist_z) hw_ge
      refine ⟨hsucc_piece, hsucc_coe, by omega, by omega⟩

private lemma chainReaches_of_chainReaches_stretchedHomeo {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e)
    (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P) (q : StretchedSpace P)
    (hq : ChainReaches (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ q)
    (hnot_fib : ¬ ∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧ q.1 = (x, (j : OnePoint ℤ))) :
    ChainReaches f x q.1.1 := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let sf := stretchedHomeo f he P
  let p : StretchedSpace P := ⟨(x, (i : OnePoint ℤ)), hmem⟩
  let y : X := q.1.1
  rw [chainReaches_iff_metric]
  intro ε hε
  have hf_uc := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) (by positivity)
  rcases hf_uc with ⟨δf, hδf_pos, hf_δf⟩
  let η : ℝ := min δf (ε / 4)
  have hη_pos : 0 < η := lt_min hδf_pos (by positivity)
  obtain ⟨M₀, htail_ball⟩ := exists_tail_subset_ball P (η := η / 2) (by positivity)
  let M : ℕ := max M₀ (k + 1)
  have htail_M : P.tail M ⊆ Metric.ball e (η / 2) :=
    (P.tail_antitone (le_max_left M₀ (k + 1))).trans htail_ball
  obtain ⟨δ_tail, hδ_tail_pos, hδ_tail⟩ := exists_pos_ball_subset_of_isClopen (P.isClopen_tail M)
  have hpiece_sep : ∀ m < M, ∃ δ > 0, ∀ z ∈ P.piece m, ∀ w ∉ P.piece m, δ ≤ dist z w :=
    fun m _ ↦ exists_pos_ball_subset_of_isClopen (P.isClopen_piece m)
  choose δm hδm_pos hδm_sep using hpiece_sep
  let S_fin : Finset ℕ := Finset.range M
  let δ_pieces : ℝ := if h : S_fin.Nonempty then
    S_fin.attach.inf' (by simpa [Finset.Nonempty] using h)
      (fun m ↦ δm m.1 (Finset.mem_range.mp m.2)) else 1
  classical
  have hδ_pieces_pos : 0 < δ_pieces := by
    by_cases hS : S_fin.Nonempty
    · simp only [δ_pieces, dite_eq_left hS, Finset.lt_inf'_iff]
      intro m _
      exact hδm_pos m.1 (Finset.mem_range.mp m.2)
    · simp only [δ_pieces, dite_eq_right hS, one_pos]
  have hδ_pieces_sep : ∀ m < M, ∀ z ∈ P.piece m, ∀ w ∉ P.piece m, δ_pieces ≤ dist z w := by
    intro m hm z hz w hw
    have hS : S_fin.Nonempty := ⟨m, Finset.mem_range.mpr hm⟩
    simp only [δ_pieces, dite_eq_left hS]
    exact le_trans
      (Finset.inf'_le (fun m' : {m' // m' ∈ S_fin} ↦ δm m'.1 (Finset.mem_range.mp m'.2))
        (Finset.mem_attach S_fin ⟨m, Finset.mem_range.mpr hm⟩))
      (hδm_sep m hm z hz w hw)
  let ε₁ : ℝ := min (min δ_tail δ_pieces) (min (1 / ((M : ℝ) + 2)) (η / (2 * (M : ℝ) + 3)))
  have hε₁_pos : 0 < ε₁ := by positivity
  let ε' : ℝ := if hxy : y = x then ε₁ else min ε₁ (dist x y / (2 * (k : ℝ) + 3))
  have hε'_pos : 0 < ε' := by
    by_cases hxy : y = x
    · simp only [ε', dite_eq_left hxy, hε₁_pos]
    · simp only [ε', dite_eq_right hxy, lt_min_iff, hε₁_pos, true_and]
      exact div_pos (dist_pos.mpr (Ne.symm hxy)) (by positivity)
  have hε'_le_ε₁ : ε' ≤ ε₁ := by
    by_cases hxy : y = x
    · simp only [ε', dite_eq_left hxy, le_rfl]
    · simp only [ε', dite_eq_right hxy, min_le_left]
  have hε'_pieces : ε' ≤ δ_pieces :=
    hε'_le_ε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε'_z : ε' ≤ 1 / ((M : ℝ) + 2) :=
    hε'_le_ε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  rcases (chainReaches_iff_metric sf p q).mp hq ε' hε'_pos with ⟨n, hn, s, hs0, hsn, hsstep⟩
  have hstep_proj_fib : ∀ t : Fin n, IsFibStep P s t →
      (sf (s t.castSucc)).1.1 = (s t.castSucc).1.1 := by
    rintro t ⟨ℓ, m, hst_eq, hst_piece, hm_lt⟩
    have hmem_m : ((s t.castSucc).1.1, (m : OnePoint ℤ)) ∈ stretchedSet P := by
      have := (s t.castSucc).2
      rwa [hst_eq] at this
    rcases (mem_stretchedSet_coe_iff_of_mem_piece P hst_piece m).mp hmem_m with ⟨hm1, hm2⟩
    have hst_sub : s t.castSucc = ⟨((s t.castSucc).1.1, (m : OnePoint ℤ)),
        mem_stretchedSet_of_mem_piece P hst_piece hm1 hm2⟩ := Subtype.ext hst_eq
    have h1 : (sf ⟨((s t.castSucc).1.1, (m : OnePoint ℤ)),
        mem_stretchedSet_of_mem_piece P hst_piece hm1 hm2⟩).1 =
        ((s t.castSucc).1.1, ((m + 1 : ℤ) : OnePoint ℤ)) :=
      stretchedHomeo_apply_lt f he P hst_piece hm1 hm_lt
    exact (congrArg (fun u ↦ (sf u).1.1) hst_sub).trans (by rw [h1])
  have hstep_proj_f : ∀ t : Fin n, ¬ IsFibStep P s t →
      (sf (s t.castSucc)).1.1 = f (s t.castSucc).1.1 := by
    intro t hnot
    rcases mem_stretchedSet_iff.mp (s t.castSucc).2 with hte | ⟨ℓ, m, htℓ, hm1, hm2, htm⟩
    · have hst_sub : s t.castSucc = ⟨(e, (s t.castSucc).1.2),
          mem_stretchedSet_of_eq_fst P e _ rfl⟩ := Subtype.ext (Prod.ext hte rfl)
      have h1 : (sf ⟨(e, (s t.castSucc).1.2), mem_stretchedSet_of_eq_fst P e _ rfl⟩).1 =
          (e, zStarShift (s t.castSucc).1.2) :=
        stretchedHomeo_apply_eq_fst f he P (s t.castSucc).1.2
      have heq := (congrArg (fun u ↦ (sf u).1.1) hst_sub).trans (by rw [h1])
      rw [heq, hte, he]
    · have hm_ge : (ℓ : ℤ) + 1 ≤ m := by
        by_contra hlt
        exact hnot ⟨ℓ, m, Prod.ext rfl htm, htℓ, not_le.mp hlt⟩
      have hm_eq : m = (ℓ : ℤ) + 1 := by omega
      subst hm_eq
      have hft_ne : f (s t.castSucc).1.1 ≠ e := fun hfe ↦
        P.ne_of_mem_piece htℓ (f.injective (hfe.trans he.symm))
      rcases P.exists_piece_of_ne hft_ne with ⟨ℓ', hfℓ'⟩
      have hst_sub : s t.castSucc = ⟨((s t.castSucc).1.1, (((ℓ : ℤ) + 1 : ℤ) : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P htℓ (by omega) le_rfl⟩ :=
        Subtype.ext (Prod.ext rfl htm)
      have h1 : (sf ⟨((s t.castSucc).1.1, (((ℓ : ℤ) + 1 : ℤ) : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P htℓ (by omega) le_rfl⟩).1 =
          (f (s t.castSucc).1.1, ((-((ℓ' : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
        stretchedHomeo_apply_top f he P htℓ hfℓ'
      exact (congrArg (fun u ↦ (sf u).1.1) hst_sub).trans (by rw [h1])
  have hfib_block : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n),
      (∀ t : ℕ, a ≤ t → (ht : t < b) → IsFibStep P s ⟨t, ht.trans_le hb⟩) →
      dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1
        (s ⟨b, Nat.lt_succ_of_le hb⟩).1.1 < η := by
    intro a b ha hb hfib
    by_cases ha_tail : (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1 ∈ P.tail M
    · have h_all_tail : ∀ t : ℕ, a ≤ t → (htb : t ≤ b) →
          (s ⟨t, Nat.lt_succ_of_le (htb.trans hb)⟩).1.1 ∈ P.tail M := by
        intro t hta htb
        induction t with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          exact ha_tail
        | succ t ih =>
          rcases eq_or_lt_of_le hta with h_eq | h_lt
          · have hta' : a = t + 1 := h_eq
            subst hta'
            exact ha_tail
          · have hprev := ih (by omega) (by omega)
            have hsf_proj := hstep_proj_fib ⟨t, by omega⟩ (hfib t (by omega) (by omega))
            have hst_dist := hsstep ⟨t, by omega⟩
            have hdist_x : dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1 < δ_tail := by
              calc
                dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1
                  = dist (sf (s (⟨t, by omega⟩ : Fin n).castSucc)).1.1
                      (s ⟨t + 1, by omega⟩).1.1 := by
                      change dist (s (⟨t, by omega⟩ : Fin n).castSucc).1.1 _ = _
                      rw [hsf_proj]
                _ ≤ dist (sf (s ⟨t, by omega⟩)) (s ⟨t + 1, by omega⟩) := le_max_left _ _
                _ < ε' := hst_dist
                _ ≤ ε₁ := hε'_le_ε₁
                _ ≤ δ_tail := (min_le_left _ _).trans (min_le_left _ _)
            by_contra hnot
            exact absurd hdist_x (not_lt.mpr (hδ_tail _ hprev _ hnot))
      have ha_ball := htail_M ha_tail
      have hb_ball := htail_M (h_all_tail b ha le_rfl)
      have htri : dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1
          (s ⟨b, Nat.lt_succ_of_le hb⟩).1.1 ≤
          dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1 e +
            dist (s ⟨b, Nat.lt_succ_of_le hb⟩).1.1 e :=
        dist_triangle_right _ _ e
      have ha_lt : dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1 e < η / 2 := ha_ball
      have hb_lt : dist (s ⟨b, Nat.lt_succ_of_le hb⟩).1.1 e < η / 2 := hb_ball
      linarith
    · have ha_ne : (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1 ≠ e := fun hxe ↦
        ha_tail (by rw [hxe]; exact P.mem_tail_self M)
      rcases P.exists_piece_of_ne ha_ne with ⟨k₀, hak₀⟩
      have hk₀_lt : k₀ < M := by
        by_contra hge
        apply ha_tail
        rw [P.tail_eq]
        exact Or.inr (mem_iUnion₂.mpr ⟨k₀, not_lt.mp hge, hak₀⟩)
      rcases mem_stretchedSet_iff.mp (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).2 with
        hae | ⟨k₀', ma, hak₀', hma1, hma2, hma_coe⟩
      · exact False.elim (ha_ne hae)
      · obtain rfl := P.eq_of_mem_piece hak₀' hak₀
        have h_all_k0 := fib_chain_walk f he P hδ_pieces_sep hε'_pieces hε'_z hsstep ha hb
          hfib hk₀_lt hak₀ hma1 hma2 hma_coe
        have hb_bound : b - a ≤ 2 * M + 2 := by
          obtain ⟨_, _, hbm1, hbm2⟩ := h_all_k0 b ha le_rfl
          omega
        have hstep_sum : ∀ d : ℕ, (hd : a + d ≤ b) →
            dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1
              (s ⟨a + d, Nat.lt_succ_of_le (hd.trans hb)⟩).1.1 ≤ (d : ℝ) * ε' := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hsf_proj := hstep_proj_fib ⟨a + d, by omega⟩ (hfib (a + d) (by omega) (by omega))
            have hst_dist := hsstep ⟨a + d, by omega⟩
            have hsingle : dist (s ⟨a + d, by omega⟩).1.1 (s ⟨a + d + 1, by omega⟩).1.1 ≤ ε' := by
              calc
                dist (s ⟨a + d, by omega⟩).1.1 (s ⟨a + d + 1, by omega⟩).1.1
                  = dist (sf (s (⟨a + d, by omega⟩ : Fin n).castSucc)).1.1
                      (s ⟨a + d + 1, by omega⟩).1.1 := by
                      change dist (s (⟨a + d, by omega⟩ : Fin n).castSucc).1.1 _ = _
                      rw [hsf_proj]
                _ ≤ dist (sf (s ⟨a + d, by omega⟩)) (s ⟨a + d + 1, by omega⟩) := le_max_left _ _
                _ ≤ ε' := hst_dist.le
            calc
              dist (s ⟨a, _⟩).1.1 (s ⟨a + (d + 1), _⟩).1.1
                ≤ dist (s ⟨a, _⟩).1.1 (s ⟨a + d, _⟩).1.1 +
                  dist (s ⟨a + d, _⟩).1.1 (s ⟨a + d + 1, _⟩).1.1 :=
                    dist_triangle _ _ _
              _ ≤ (d : ℝ) * ε' + ε' := add_le_add hprev hsingle
              _ = ((d + 1 : ℕ) : ℝ) * ε' := by push_cast; ring
        have hdist_b := hstep_sum (b - a) (by omega)
        have hsimp : (⟨a + (b - a), by omega⟩ : Fin (n + 1)) = ⟨b, Nat.lt_succ_of_le hb⟩ :=
          Fin.ext (by simp; omega)
        rw [hsimp] at hdist_b
        have hmul : ((b - a : ℕ) : ℝ) * ε' < η := by
          have hba_r : ((b - a : ℕ) : ℝ) ≤ 2 * (M : ℝ) + 2 := by exact_mod_cast hb_bound
          have hε'_η : ε' ≤ η / (2 * (M : ℝ) + 3) :=
            hε'_le_ε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
          calc
            ((b - a : ℕ) : ℝ) * ε' ≤ (2 * (M : ℝ) + 2) * (η / (2 * (M : ℝ) + 3)) :=
              mul_le_mul hba_r hε'_η hε'_pos.le (by positivity)
            _ < (2 * (M : ℝ) + 3) * (η / (2 * (M : ℝ) + 3)) := by
              apply mul_lt_mul_of_pos_right (by linarith) (div_pos hη_pos (by positivity))
            _ = η := mul_div_cancel₀ η (by positivity)
        exact hdist_b.trans_lt hmul
  have hex_fstep : ∃ t : Fin n, ¬ IsFibStep P s t := by
    by_contra hall
    push Not at hall
    have hall' : ∀ t : ℕ, 0 ≤ t → (ht2 : t < n) → IsFibStep P s ⟨t, ht2⟩ := fun t _ ht2 ↦
      hall ⟨t, ht2⟩
    have hs0_fst : (s ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩).1.1 ∈ P.piece k := by
      change (s 0).1.1 ∈ P.piece k
      rw [hs0]
      exact hx
    have hs0_snd : (s ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩).1.2 = (i : OnePoint ℤ) := by
      change (s 0).1.2 = (i : OnePoint ℤ)
      rw [hs0]
    have h_all := fib_chain_walk f he P hδ_pieces_sep hε'_pieces hε'_z hsstep (Nat.zero_le n)
      le_rfl hall' (by omega) hs0_fst hi1 hi2 hs0_snd
    by_cases hxy : y = x
    · obtain ⟨_, hn_coe, _, hn_le⟩ := h_all n (Nat.zero_le n) le_rfl
      have hsn' : s ⟨n, Nat.lt_succ_of_le le_rfl⟩ = q := by
        change s (Fin.last n) = q
        exact hsn
      rw [hsn'] at hn_coe
      exact hnot_fib ⟨i + (n : ℤ), by omega, hn_le, Prod.ext hxy (by simpa using hn_coe)⟩
    · obtain ⟨_, _, _, hn_le⟩ := h_all n (Nat.zero_le n) le_rfl
      have hn_bound : n ≤ 2 * k + 2 := by omega
      have hsum : ∀ t : ℕ, (ht : t ≤ n) →
          dist (s ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩).1.1
            (s ⟨t, Nat.lt_succ_of_le ht⟩).1.1 ≤ (t : ℝ) * ε' := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have hsf_proj := hstep_proj_fib ⟨t, by omega⟩ (hall ⟨t, by omega⟩)
          have hst_dist := hsstep ⟨t, by omega⟩
          have hsingle : dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1 ≤ ε' := by
            calc
              dist (s ⟨t, by omega⟩).1.1 (s ⟨t + 1, by omega⟩).1.1
                = dist (sf (s (⟨t, by omega⟩ : Fin n).castSucc)).1.1
                    (s ⟨t + 1, by omega⟩).1.1 := by
                    change dist (s (⟨t, by omega⟩ : Fin n).castSucc).1.1 _ = _
                    rw [hsf_proj]
              _ ≤ dist (sf (s ⟨t, by omega⟩)) (s ⟨t + 1, by omega⟩) := le_max_left _ _
              _ ≤ ε' := hst_dist.le
          calc
            dist (s ⟨0, _⟩).1.1 (s ⟨t + 1, _⟩).1.1
              ≤ dist (s ⟨0, _⟩).1.1 (s ⟨t, _⟩).1.1 +
                dist (s ⟨t, _⟩).1.1 (s ⟨t + 1, _⟩).1.1 := dist_triangle _ _ _
            _ ≤ (t : ℝ) * ε' + ε' := add_le_add (ih (by omega)) hsingle
            _ = ((t + 1 : ℕ) : ℝ) * ε' := by push_cast; ring
      have hdist_xy := hsum n le_rfl
      have hs0' : (s ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩).1.1 = x := by
        change (s 0).1.1 = x
        rw [hs0]
      have hsn' : (s ⟨n, Nat.lt_succ_of_le le_rfl⟩).1.1 = y := by
        change (s (Fin.last n)).1.1 = y
        rw [hsn]
      rw [hs0', hsn'] at hdist_xy
      have hn_r : (n : ℝ) ≤ 2 * (k : ℝ) + 2 := by exact_mod_cast hn_bound
      have hε'_div : ε' ≤ dist x y / (2 * (k : ℝ) + 3) := by
        simp only [ε', dite_eq_right hxy, min_le_right]
      have hlt : (n : ℝ) * ε' < dist x y := by
        calc
          (n : ℝ) * ε' ≤ (2 * (k : ℝ) + 2) * (dist x y / (2 * (k : ℝ) + 3)) :=
            mul_le_mul hn_r hε'_div hε'_pos.le (by positivity)
          _ < (2 * (k : ℝ) + 3) * (dist x y / (2 * (k : ℝ) + 3)) := by
            apply mul_lt_mul_of_pos_right (by linarith)
              (div_pos (dist_pos.mpr (Ne.symm hxy)) (by positivity))
          _ = dist x y := mul_div_cancel₀ (dist x y) (by positivity)
      linarith
  let F : Finset (Fin n) := Finset.univ.filter (fun t ↦ ¬ IsFibStep P s t)
  have hF_ne : F.Nonempty := by
    rcases hex_fstep with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let r : ℕ := F.card
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr hF_ne
  let ts : Fin r ↪o Fin n := F.orderEmbOfFin rfl
  let w : Fin (r + 1) → X := fun u ↦
    if hu0 : u.1 = 0 then x
    else if hur : u.1 = r then y
    else (s ⟨(ts ⟨u.1 - 1, by omega⟩).1 + 1, by omega⟩).1.1
  have h_between_fib : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n),
      (∀ t : Fin n, a ≤ t.1 → t.1 < b → IsFibStep P s t) →
      dist (s ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩).1.1
        (s ⟨b, Nat.lt_succ_of_le hb⟩).1.1 < η := fun a b ha hb h ↦
    hfib_block a b ha hb fun t hta htb ↦ h ⟨t, htb.trans_le hb⟩ hta htb
  have hw0 : w 0 = x := by
    dsimp only [w]
    exact dite_eq_left rfl
  have hwr : w (Fin.last r) = y := by
    dsimp only [w]
    rw [dite_eq_right (by simp; omega), dite_eq_left (by simp)]
  refine ⟨r, hr_pos, w, hw0, hwr, fun u ↦ ?_⟩
  let tu : Fin n := ts ⟨u.1, u.2⟩
  have htu_mem : tu ∈ F := Finset.orderEmbOfFin_mem F rfl ⟨u.1, u.2⟩
  have htu_not : ¬ IsFibStep P s tu := (Finset.mem_filter.mp htu_mem).2
  have h_left_block : dist (w u.castSucc) (s tu.castSucc).1.1 < δf := by
    by_cases hu0 : u.1 = 0
    · have hwu : w u.castSucc = x := by
        dsimp only [w]
        exact dite_eq_left (by simp [hu0])
      have hx_eq : x = (s ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩).1.1 := by
        change x = (s 0).1.1
        rw [hs0]
      rw [hwu, hx_eq]
      refine (h_between_fib 0 tu.1 (Nat.zero_le _) tu.2.le fun t _ ht_lt ↦ ?_).trans_le
        (min_le_left _ _)
      by_contra hnot
      have htF : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩
      have htr : t ∈ Set.range ts := by rwa [Finset.range_orderEmbOfFin F rfl]
      rcases htr with ⟨idx, hidx_eq⟩
      have hlt_val : ts idx < tu := by
        change (ts idx).1 < tu.1
        rw [hidx_eq]
        exact ht_lt
      have hidx_lt : idx.1 < u.1 := (ts.lt_iff_lt).mp hlt_val
      omega
    · have hwu : w u.castSucc =
          (s ⟨(ts ⟨u.1 - 1, by omega⟩).1 + 1, by omega⟩).1.1 := by
        dsimp only [w]
        rw [dite_eq_right (by simp [hu0]), dite_eq_right (by simp; omega)]
        simp only [Fin.val_castSucc]
      rw [hwu]
      let prev := ts ⟨u.1 - 1, by omega⟩
      have hprev_lt : prev.1 < tu.1 := by
        exact ts.strictMono (show (⟨u.1 - 1, by omega⟩ : Fin r) < ⟨u.1, u.2⟩ by
          simp [Fin.lt_def]; omega)
      refine (h_between_fib (prev.1 + 1) tu.1 hprev_lt tu.2.le fun t ht_ge ht_lt ↦ ?_).trans_le
        (min_le_left _ _)
      by_contra hnot
      have htF : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩
      have htr : t ∈ Set.range ts := by rwa [Finset.range_orderEmbOfFin F rfl]
      rcases htr with ⟨idx, hidx_eq⟩
      have hlt_prev : prev < t := Nat.lt_of_succ_le ht_ge
      have hlt_tu : t < tu := ht_lt
      rw [← hidx_eq] at hlt_prev hlt_tu
      have h1 : u.1 - 1 < idx.1 := (ts.lt_iff_lt).mp hlt_prev
      have h2 : idx.1 < u.1 := (ts.lt_iff_lt).mp hlt_tu
      omega
  have hf_left : dist (f (w u.castSucc)) (f (s tu.castSucc).1.1) < ε / 4 := hf_δf h_left_block
  have hmid : dist (f (s tu.castSucc).1.1) (s tu.succ).1.1 < ε / 4 := by
    have hsf_proj := hstep_proj_f tu htu_not
    calc
      dist (f (s tu.castSucc).1.1) (s tu.succ).1.1
        = dist (sf (s tu.castSucc)).1.1 (s tu.succ).1.1 := by rw [hsf_proj]
      _ ≤ dist (sf (s tu.castSucc)) (s tu.succ) := le_max_left _ _
      _ < ε' := hsstep tu
      _ ≤ ε₁ := hε'_le_ε₁
      _ ≤ η / (2 * (M : ℝ) + 3) := (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ η := div_le_self hη_pos.le (by linarith)
      _ ≤ ε / 4 := min_le_right _ _
  have h_right_block : dist (s tu.succ).1.1 (w u.succ) < ε / 4 := by
    by_cases hur : u.1 + 1 = r
    · have hwu : w u.succ = y := by
        dsimp only [w]
        rw [dite_eq_right (by simp), dite_eq_left (by simp [hur])]
      have hy_eq : y = (s ⟨n, Nat.lt_succ_of_le le_rfl⟩).1.1 := by
        change y = (s (Fin.last n)).1.1
        rw [hsn]
      rw [hwu, hy_eq]
      refine (h_between_fib (tu.1 + 1) n tu.2 (le_refl n) fun t ht_ge _ ↦ ?_).trans_le
        (min_le_right _ _)
      by_contra hnot
      have htF : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩
      have htr : t ∈ Set.range ts := by rwa [Finset.range_orderEmbOfFin F rfl]
      rcases htr with ⟨idx, hidx_eq⟩
      have hlt_tu : tu < t := Nat.lt_of_succ_le ht_ge
      rw [← hidx_eq] at hlt_tu
      have h1 : u.1 < idx.1 := (ts.lt_iff_lt).mp hlt_tu
      omega
    · have hwu : w u.succ = (s ⟨tu.1 + 1, by omega⟩).1.1 := by
        dsimp only [w]
        rw [dite_eq_right (by simp), dite_eq_right (by simp [hur])]
        rfl
      have hsucc_eq : s tu.succ = s ⟨tu.1 + 1, by omega⟩ := rfl
      rw [hwu, hsucc_eq, dist_self]
      positivity
  calc
    dist (f (w u.castSucc)) (w u.succ)
      ≤ dist (f (w u.castSucc)) (f (s tu.castSucc).1.1) +
        dist (f (s tu.castSucc).1.1) (w u.succ) := dist_triangle _ _ _
    _ ≤ dist (f (w u.castSucc)) (f (s tu.castSucc).1.1) +
        (dist (f (s tu.castSucc).1.1) (s tu.succ).1.1 + dist (s tu.succ).1.1 (w u.succ)) :=
          add_le_add_right (dist_triangle _ _ _) _
    _ < ε / 4 + (ε / 4 + ε / 4) := add_lt_add hf_left (add_lt_add hmid h_right_block)
    _ < ε := by linarith

/-- Exact characterization of the chain relation $\mathcal{C}(sf)(x, i)$ for $x \in D_k$ and
$-(k + 1) \le i \le k + 1$, including the forward fiber segment $\{(x, j) \mid i < j \le k + 1\}$.
-/
theorem chainReaches_stretchedHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ}
    {x : X} (hx : x ∈ P.piece k) {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    {q : StretchedSpace P | ChainReaches (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ q} =
      stretchedProj P ⁻¹' {y : X | ChainReaches f x y} ∪
        {q : StretchedSpace P |
          ∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧ q.1 = (x, (j : OnePoint ℤ))} := by
  let sf := stretchedHomeo f he P
  let p : StretchedSpace P := ⟨(x, (i : OnePoint ℤ)), hmem⟩
  ext q
  simp only [mem_union, mem_ofPred_eq, mem_preimage, stretchedProj_def]
  constructor
  · intro hq
    by_cases hfib : ∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧ q.1 = (x, (j : OnePoint ℤ))
    · exact Or.inr hfib
    · exact Or.inl (chainReaches_of_chainReaches_stretchedHomeo f he P hx hi1 hi2 hmem q hq hfib)
  · rintro (hcr | ⟨j, hij, hj_le, hqeq⟩)
    · exact chainReaches_stretchedHomeo_of_chainReaches f he P hmem q hcr
    · have hqorb : q ∈ orbit sf p := by
        refine ⟨(j - i).toNat, by omega, Subtype.ext ?_⟩
        rw [stretchedHomeo_iterate_within_fiber f he P hx hi1 (j - i).toNat (by omega) hmem, hqeq]
        congr 2; omega
      exact wandersTo_subset_chainReaches sf.continuous p (orbit_subset_wandersTo sf p hqorb)

end ChainProperties

section RemainingProperties

/-- Pointwise recurrence equivalence for $(x, i) \in sX$ with $x \in D_k$. -/
theorem isRecurrentPt_stretchedHomeo_iff {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    Dynamics.IsRecurrentPt (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ ↔
      Dynamics.IsRecurrentPt f x := by
  rw [isRecurrentPt_iff_mem_omegaLimitSet, isRecurrentPt_iff_mem_omegaLimitSet,
    omegaLimitSet_stretchedHomeo f he P hx hi1 hi2 hmem]
  rfl

/-- Pointwise nonwandering equivalence for $(x, i) \in sX$ with $x \in D_k$. -/
theorem isNonwanderingPt_stretchedHomeo_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X}
    (hx : x ∈ P.piece k) {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    Dynamics.IsNonwanderingPt (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ ↔
      Dynamics.IsNonwanderingPt f x := by
  change (⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P) ∈
      Dynamics.nonwanderingSet (stretchedHomeo f he P) ↔
    x ∈ Dynamics.nonwanderingSet f
  rw [← wandersTo_self_iff_mem_nonwanderingSet, ← wandersTo_self_iff_mem_nonwanderingSet]
  have hset := wandersTo_stretchedHomeo f he P hx hi1 hi2 hmem
  have hmem_iff := congrArg (fun S : Set (StretchedSpace P) ↦
    (⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P) ∈ S) hset
  simp only [mem_ofPred_eq, mem_union, mem_preimage, stretchedProj_def, Prod.mk.injEq,
    OnePoint.coe_eq_coe, true_and] at hmem_iff
  rw [hmem_iff]
  constructor
  · rintro (h | ⟨j, hij, _, hji⟩)
    · exact h
    · omega
  · exact Or.inl

/-- Self chain-reachability equivalence for $(x, i) \in sX$ with $x \in D_k$. -/
theorem chainReaches_self_stretchedHomeo_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ}
    {x : X} (hx : x ∈ P.piece k) {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    ChainReaches (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩
        ⟨(x, (i : OnePoint ℤ)), hmem⟩ ↔
      ChainReaches f x x := by
  have hset := chainReaches_stretchedHomeo f he P hx hi1 hi2 hmem
  have hmem_iff := congrArg (fun S : Set (StretchedSpace P) ↦
    (⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P) ∈ S) hset
  simp only [mem_ofPred_eq, mem_union, mem_preimage, stretchedProj_def, Prod.mk.injEq,
    OnePoint.coe_eq_coe, true_and] at hmem_iff
  rw [hmem_iff]
  constructor
  · rintro (h | ⟨j, hij, _, hji⟩)
    · exact h
    · omega
  · exact Or.inl

/-- Pointwise chain-recurrence equivalence for $(x, i) \in sX$ with $x \in D_k$. -/
theorem isChainRecurrentPt_stretchedHomeo_iff {X : Type*} [UniformSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ}
    {x : X} (hx : x ∈ P.piece k) {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    Dynamics.IsChainRecurrentPt (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ ↔
      Dynamics.IsChainRecurrentPt f x := by
  change (⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P) ∈
      Dynamics.chainRecurrentSet (stretchedHomeo f he P) ↔
    x ∈ Dynamics.chainRecurrentSet f
  rw [← chainReaches_self_iff_mem_chainRecurrentSet,
    ← chainReaches_self_iff_mem_chainRecurrentSet]
  exact chainReaches_self_stretchedHomeo_iff f he P hx hi1 hi2 hmem

/-- If $\mathrm{Rec}(f) = \{e\}$, then $\mathrm{Rec}(sf) = \{(e, *)\}$. -/
theorem recurrentSet_stretchedHomeo_eq_singleton {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) (hrec : Dynamics.recurrentSet f = {e}) :
    Dynamics.recurrentSet (stretchedHomeo f he P) = {stretchedBase P} := by
  ext q
  rw [Dynamics.mem_recurrentSet_iff, mem_singleton_iff]
  constructor
  · intro hq
    rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · induction hq2 : q.1.2 using OnePoint.rec with
      | infty => exact Subtype.ext (Prod.ext hqe hq2)
      | coe j =>
        exfalso
        have hqeq : q = ⟨(e, (j : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
          Subtype.ext (Prod.ext hqe hq2)
        rw [hqeq, isRecurrentPt_iff_mem_omegaLimitSet,
          omegaLimitSet_stretchedHomeo_e_coe f he P j, mem_singleton_iff] at hq
        have hval := congrArg (fun p : StretchedSpace P ↦ p.1.2) hq
        exact OnePoint.coe_ne_infty j hval
    · exfalso
      have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩ :=
        Subtype.ext (Prod.ext rfl hqi)
      rw [hqeq, isRecurrentPt_stretchedHomeo_iff f he P hqk hi1 hi2] at hq
      have hmem_e : q.1.1 ∈ Dynamics.recurrentSet f := hq
      rw [hrec, mem_singleton_iff] at hmem_e
      exact P.ne_of_mem_piece hqk hmem_e
  · rintro rfl
    rw [isRecurrentPt_iff_mem_omegaLimitSet, mem_omegaLimitSet_iff_isOpen]
    intro V _ hV N
    exact ⟨N, le_rfl, by rw [Function.IsFixedPt.iterate (stretchedHomeo_base f he P) N]; exact hV⟩

/-- Isolated-point characterization: for $x \in D_k$ and $-(k+1) \le i \le k+1$, $(x, i)$ is
isolated in $sX$ if and only if $x$ is isolated in $X$. -/
theorem isOpen_singleton_stretchedSpace_iff {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    IsOpen ({(⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P)} : Set (StretchedSpace P)) ↔
      IsOpen ({x} : Set X) := by
  constructor
  · intro hopen
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨W, hWo, hWeq⟩
    have hxW : (x, (i : OnePoint ℤ)) ∈ W := by
      change (⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P) ∈ Subtype.val ⁻¹' W
      rw [hWeq]
      exact mem_singleton _
    rcases mem_nhds_prod_iff.mp (hWo.mem_nhds hxW) with ⟨UX, hUX, UZ, hUZ, hsub⟩
    rcases mem_nhds_iff.mp hUX with ⟨U₁, hU₁_sub, hU₁o, hxU₁⟩
    have hiZ : (i : OnePoint ℤ) ∈ UZ := mem_of_mem_nhds hUZ
    have heq : {x} = U₁ ∩ P.piece k := by
      ext y
      constructor
      · rintro rfl
        exact ⟨hxU₁, hx⟩
      · rintro ⟨hyU₁, hyk⟩
        have hy_mem : (y, (i : OnePoint ℤ)) ∈ stretchedSet P :=
          mem_stretchedSet_of_mem_piece P hyk hi1 hi2
        have hyW : (⟨(y, (i : OnePoint ℤ)), hy_mem⟩ : StretchedSpace P) ∈ Subtype.val ⁻¹' W :=
          hsub ⟨hU₁_sub hyU₁, hiZ⟩
        rw [hWeq, mem_singleton_iff] at hyW
        exact congrArg (fun p : StretchedSpace P ↦ p.1.1) hyW
    rw [heq]
    exact hU₁o.inter (P.isClopen_piece k).isOpen
  · intro hxo
    have hZo : IsOpen ({(i : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    have hpre : Subtype.val ⁻¹' (({x} : Set X) ×ˢ {(i : OnePoint ℤ)}) =
        {(⟨(x, (i : OnePoint ℤ)), hmem⟩ : StretchedSpace P)} := by
      ext q
      simp [Subtype.ext_iff, Prod.ext_iff]
    rw [← hpre]
    exact (hxo.prod hZo).preimage continuous_subtype_val

/-- Topological transitivity of $(X, f)$ transfers to $(sX, sf)$. -/
theorem isTopologicallyTransitive_stretchedHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e)
    (hf : IsTopologicallyTransitive f) :
    IsTopologicallyTransitive (stretchedHomeo f he P) := by
  rcases P.frequently_nonempty 0 with ⟨k₀, _, x₀, hx₀⟩
  have _ : Nonempty X := ⟨x₀⟩
  rcases (isTopologicallyTransitive_iff_nonempty_transitivePts f).mp hf with ⟨x, hx_trans⟩
  have hxe : x ≠ e := by
    rintro rfl
    have he_omega : omegaLimitSet f x = {x} := by
      ext y
      rw [mem_singleton_iff, mem_omegaLimitSet_iff_isOpen]
      constructor
      · intro hy
        by_contra hne
        rcases t2_separation hne with ⟨U, V, hUo, hVo, hyU, hxV, hdisj⟩
        rcases hy U hUo hyU 0 with ⟨n, _, hfn⟩
        rw [Function.IsFixedPt.iterate he n] at hfn
        exact hdisj.notMem_of_mem_left hfn hxV
      · rintro rfl V _ hxV N
        exact ⟨N, le_rfl, by rwa [Function.IsFixedPt.iterate he N]⟩
    rw [mem_transitivePts_iff, he_omega] at hx_trans
    have huniv_sing : ({x} : Set X) = Set.univ := hx_trans
    exact P.not_isOpen_singleton (huniv_sing ▸ isOpen_univ)
  rcases P.exists_piece_of_ne hxe with ⟨k, hxk⟩
  let p : StretchedSpace P :=
    ⟨(x, ((0 : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hxk (by omega) (by omega)⟩
  have hp_trans : p ∈ transitivePts (stretchedHomeo f he P) := by
    rw [mem_transitivePts_iff, omegaLimitSet_stretchedHomeo f he P hxk (by omega) (by omega),
      mem_transitivePts_iff.mp hx_trans, preimage_univ]
  exact (isTopologicallyTransitive_iff_nonempty_transitivePts (stretchedHomeo f he P)).mpr
    ⟨p, hp_trans⟩

/-- Chain transitivity of $(X, f)$ transfers to $(sX, sf)$. -/
theorem isChainTransitive_stretchedHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e)
    (hf : IsChainTransitive f) :
    IsChainTransitive (stretchedHomeo f he P) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let sf := stretchedHomeo f he P
  refine isChainTransitive_of_exists_base ⟨stretchedBase P, fun q ↦ ⟨?_, ?_⟩⟩
  · rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · induction hq2 : q.1.2 using OnePoint.rec with
      | infty =>
        have hqbase : q = stretchedBase P := Subtype.ext (Prod.ext hqe hq2)
        subst hqbase
        exact wandersTo_subset_chainReaches sf.continuous _
          (orbit_subset_wandersTo sf _ ⟨1, le_rfl, stretchedHomeo_base f he P⟩)
      | coe i =>
        have hqeq : q = ⟨(e, (i : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
          Subtype.ext (Prod.ext hqe hq2)
        rw [hqeq]
        exact wandersTo_subset_chainReaches sf.continuous _
          (omegaLimitSet_subset_wandersTo sf _
            (by rw [omegaLimitSet_stretchedHomeo_e_coe f he P i]; exact mem_singleton _))
    · have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩ :=
        Subtype.ext (Prod.ext rfl hqi)
      rw [hqeq]
      exact chainReaches_stretchedHomeo_of_chainReaches f he P
        (mem_stretchedSet_of_mem_piece P hqk hi1 hi2) (stretchedBase P) (hf q.1.1 e)
  · rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · induction hq2 : q.1.2 using OnePoint.rec with
      | infty =>
        have hqbase : q = stretchedBase P := Subtype.ext (Prod.ext hqe hq2)
        subst hqbase
        exact wandersTo_subset_chainReaches sf.continuous _
          (orbit_subset_wandersTo sf _ ⟨1, le_rfl, stretchedHomeo_base f he P⟩)
      | coe i =>
        have hqeq : q = ⟨(e, (i : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
          Subtype.ext (Prod.ext hqe hq2)
        rw [hqeq, chainReaches_symm_iff sf]
        exact wandersTo_subset_chainReaches sf.symm.continuous _
          (omegaLimitSet_subset_wandersTo sf.symm _
            (by
              change stretchedBase P ∈ alphaLimitSet sf _
              rw [alphaLimitSet_stretchedHomeo_e_coe f he P i]
              exact mem_singleton _))
    · have he_symm : f.symm e = e := f.symm_apply_eq.mpr he.symm
      rw [chainReaches_symm_iff sf, chainReaches_conj (stretchedFlipOn P) sf.symm
        (stretchedHomeo f.symm he_symm P) (stretchedFlipOn_stretchedHomeo_symm f he P),
        stretchedFlipOn_base]
      have hflip : stretchedFlipOn P q = ⟨(q.1.1, ((-i : ℤ) : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P hqk (by omega) (by omega)⟩ :=
        Subtype.ext (by simp [hqi])
      rw [hflip]
      exact chainReaches_stretchedHomeo_of_chainReaches f.symm he_symm P
        (mem_stretchedSet_of_mem_piece P hqk (by omega) (by omega)) (stretchedBase P)
        ((chainReaches_symm_iff f e q.1.1).mp (hf e q.1.1))

/-- If $A \subseteq X$ is closed and $f$-invariant, then $\pi^{-1}(A)$ is closed and
$sf$-invariant in `StretchedSpace P`. -/
theorem isClosedInvariant_stretchedProj_preimage {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {A : Set X} (hA : IsClosedInvariant f A) :
    IsClosedInvariant (stretchedHomeo f he P) (stretchedProj P ⁻¹' A) := by
  refine ⟨hA.1.preimage (continuous_stretchedProj P), ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_stretchedSet_iff.mp p.2 with hpe | ⟨k, i, hpk, hi1, hi2, hpi⟩
    · have hstep : (stretchedHomeo f he P p).1 = (e, zStarShift p.1.2) := by
        have hpeq : p = ⟨(e, p.1.2), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
          Subtype.ext (Prod.ext hpe rfl)
        exact (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hpeq).trans
          (stretchedHomeo_apply_eq_fst f he P p.1.2)
      rw [mem_preimage, stretchedProj_def, hstep]
      rw [mem_preimage, stretchedProj_def, hpe] at hp
      exact hp
    · by_cases hilt : i < (k : ℤ) + 1
      · have hpeq : p = ⟨(p.1.1, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hpk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hpi)
        have hstep : (stretchedHomeo f he P p).1 = (p.1.1, ((i + 1 : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hpeq).trans
            (stretchedHomeo_apply_lt f he P hpk hi1 hilt)
        rw [mem_preimage, stretchedProj_def, hstep]
        exact hp
      · have hi_eq : i = (k : ℤ) + 1 := by omega
        subst hi_eq
        have hfp_ne : f p.1.1 ≠ e := fun hfe ↦
          P.ne_of_mem_piece hpk (f.injective (hfe.trans he.symm))
        rcases P.exists_piece_of_ne hfp_ne with ⟨ℓ, hfℓ⟩
        have hpeq : p = ⟨(p.1.1, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hpk (by omega) le_rfl⟩ :=
          Subtype.ext (Prod.ext rfl hpi)
        have hstep : (stretchedHomeo f he P p).1 =
            (f p.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hpeq).trans
            (stretchedHomeo_apply_top f he P hpk hfℓ)
        rw [mem_preimage, stretchedProj_def, hstep]
        exact hA.2.subset (mem_image_of_mem f hp)
  · intro hq
    refine ⟨(stretchedHomeo f he P).symm q, ?_, (stretchedHomeo f he P).apply_symm_apply q⟩
    rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · have hqeq : q = ⟨(e, q.1.2), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
        Subtype.ext (Prod.ext hqe rfl)
      have hstep : ((stretchedHomeo f he P).symm q).1 = (e, zStarShift.symm q.1.2) :=
        (congrArg (fun u ↦ ((stretchedHomeo f he P).symm u).1) hqeq).trans
          (stretchedHomeo_symm_apply_eq_fst f he P q.1.2)
      rw [mem_preimage, stretchedProj_def, hstep]
      rw [mem_preimage, stretchedProj_def, hqe] at hq
      exact hq
    · by_cases higt : -((k : ℤ) + 1) < i
      · have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hqi)
        have hstep : ((stretchedHomeo f he P).symm q).1 =
            (q.1.1, ((i - 1 : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ ((stretchedHomeo f he P).symm u).1) hqeq).trans
            (stretchedHomeo_symm_apply_gt f he P hqk higt hi2)
        rw [mem_preimage, stretchedProj_def, hstep]
        exact hq
      · have hi_eq : i = -((k : ℤ) + 1) := by omega
        subst hi_eq
        have hfq_ne : f.symm q.1.1 ≠ e := fun hfe ↦
          P.ne_of_mem_piece hqk (f.symm.injective (hfe.trans (f.symm_apply_eq.mpr he.symm).symm))
        rcases P.exists_piece_of_ne hfq_ne with ⟨ℓ', hfℓ'⟩
        have hqeq : q = ⟨(q.1.1, ((-((k : ℤ) + 1) : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hqk le_rfl (by omega)⟩ :=
          Subtype.ext (Prod.ext rfl hqi)
        have hstep : ((stretchedHomeo f he P).symm q).1 =
            (f.symm q.1.1, (((ℓ' : ℤ) + 1 : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ ((stretchedHomeo f he P).symm u).1) hqeq).trans
            (stretchedHomeo_symm_apply_bot f he P hqk hfℓ')
        rw [mem_preimage, stretchedProj_def, hstep]
        exact mapsTo_symm_of_image_eq f hA.2 hq

/-- Homeomorphism between the restricted stretched suspension
`StretchedSpace (P.restrict heA hnot)` and the subspace $\pi^{-1}(A) \subseteq sX$. -/
def stretchedRestrictEquiv {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)
    {A : Set X} (heA : e ∈ A) (hnot : ¬ IsOpen ({(⟨e, heA⟩ : A)} : Set A)) :
    StretchedSpace (P.restrict heA hnot) ≃ₜ ↥(stretchedProj P ⁻¹' A) where
  toFun q :=
    ⟨⟨(q.1.1.1, q.1.2), by
      rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
      · exact mem_stretchedSet_of_eq_fst P q.1.1.1 q.1.2 (congrArg Subtype.val hqe)
      · rw [hqi]
        exact mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩, q.1.1.2⟩
  invFun q :=
    ⟨(⟨q.1.1.1, q.2⟩, q.1.1.2), by
      rcases mem_stretchedSet_iff.mp q.1.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
      · exact mem_stretchedSet_of_eq_fst (P.restrict heA hnot) ⟨q.1.1.1, q.2⟩ q.1.1.2
          (Subtype.ext hqe)
      · rw [hqi]
        exact mem_stretchedSet_of_mem_piece (P.restrict heA hnot) hqk hi1 hi2⟩
  left_inv q := by rcases q with ⟨⟨⟨x, hxA⟩, a⟩, hq⟩; rfl
  right_inv q := by rcases q with ⟨⟨⟨x, a⟩, hq⟩, hxA⟩; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ (continuous_snd.comp (continuous_subtype_val.comp
      continuous_subtype_val))
    exact Continuous.subtype_mk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _

/-- `stretchedRestrictEquiv` conjugates the stretched suspension of $(A, f|_A)$ to the restriction
of $(sX, sf)$ to $\pi^{-1}(A)$. -/
theorem stretchedRestrictEquiv_conj {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {A : Set X} (hA : IsClosedInvariant f A)
    (heA : e ∈ A) (hnot : ¬ IsOpen ({(⟨e, heA⟩ : A)} : Set A))
    (q : StretchedSpace (P.restrict heA hnot)) :
    stretchedRestrictEquiv P heA hnot
        (stretchedHomeo (restrictHomeo f hA.2) (Subtype.ext he :
          restrictHomeo f hA.2 ⟨e, heA⟩ = ⟨e, heA⟩) (P.restrict heA hnot) q) =
      restrictHomeo (stretchedHomeo f he P)
        (isClosedInvariant_stretchedProj_preimage f he P hA).2
        (stretchedRestrictEquiv P heA hnot q) := by
  let PA := P.restrict heA hnot
  let fA := restrictHomeo f hA.2
  have heA_fix : fA ⟨e, heA⟩ = ⟨e, heA⟩ := Subtype.ext he
  apply Subtype.ext
  apply Subtype.ext
  rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
  · have hqeq : q = ⟨(⟨e, heA⟩, q.1.2), mem_stretchedSet_of_eq_fst PA ⟨e, heA⟩ _ rfl⟩ :=
      Subtype.ext (Prod.ext hqe rfl)
    have hqe_val : q.1.1.1 = e := congrArg Subtype.val hqe
    have h_lhs : (stretchedHomeo fA heA_fix PA q).1 = (⟨e, heA⟩, zStarShift q.1.2) :=
      (congrArg (fun u ↦ (stretchedHomeo fA heA_fix PA u).1) hqeq).trans
        (stretchedHomeo_apply_eq_fst fA heA_fix PA q.1.2)
    have hr : (stretchedRestrictEquiv P heA hnot q).1 =
        ⟨(e, q.1.2), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
      Subtype.ext (Prod.ext hqe_val rfl)
    have h_rhs : (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1 =
        (e, zStarShift q.1.2) :=
      (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hr).trans
        (stretchedHomeo_apply_eq_fst f he P q.1.2)
    change ((stretchedHomeo fA heA_fix PA q).1.1.1, (stretchedHomeo fA heA_fix PA q).1.2) =
      (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1
    rw [h_lhs, h_rhs]
  · have hqk' : q.1.1.1 ∈ P.piece k := hqk
    by_cases hilt : i < (k : ℤ) + 1
    · have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece PA hqk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hqi)
      have h_lhs : (stretchedHomeo fA heA_fix PA q).1 =
          (q.1.1, ((i + 1 : ℤ) : OnePoint ℤ)) :=
        (congrArg (fun u ↦ (stretchedHomeo fA heA_fix PA u).1) hqeq).trans
          (stretchedHomeo_apply_lt fA heA_fix PA hqk hi1 hilt)
      have hr : (stretchedRestrictEquiv P heA hnot q).1 =
          ⟨(q.1.1.1, (i : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hqk' hi1 hi2⟩ :=
        Subtype.ext (Prod.ext rfl hqi)
      have h_rhs : (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1 =
          (q.1.1.1, ((i + 1 : ℤ) : OnePoint ℤ)) :=
        (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hr).trans
          (stretchedHomeo_apply_lt f he P hqk' hi1 hilt)
      change ((stretchedHomeo fA heA_fix PA q).1.1.1, (stretchedHomeo fA heA_fix PA q).1.2) =
        (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1
      rw [h_lhs, h_rhs]
    · have hi_eq : i = (k : ℤ) + 1 := by omega
      subst hi_eq
      have hfq_ne : f q.1.1.1 ≠ e := fun hfe ↦
        P.ne_of_mem_piece hqk' (f.injective (hfe.trans he.symm))
      rcases P.exists_piece_of_ne hfq_ne with ⟨ℓ, hfℓ⟩
      have hfℓ_A : fA q.1.1 ∈ PA.piece ℓ := hfℓ
      have hqeq : q = ⟨(q.1.1, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece PA hqk (by omega) le_rfl⟩ :=
        Subtype.ext (Prod.ext rfl hqi)
      have h_lhs : (stretchedHomeo fA heA_fix PA q).1 =
          (fA q.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
        (congrArg (fun u ↦ (stretchedHomeo fA heA_fix PA u).1) hqeq).trans
          (stretchedHomeo_apply_top fA heA_fix PA hqk hfℓ_A)
      have hr : (stretchedRestrictEquiv P heA hnot q).1 =
          ⟨(q.1.1.1, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hqk' (by omega) le_rfl⟩ :=
        Subtype.ext (Prod.ext rfl hqi)
      have h_rhs : (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1 =
          (f q.1.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
        (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hr).trans
          (stretchedHomeo_apply_top f he P hqk' hfℓ)
      change ((stretchedHomeo fA heA_fix PA q).1.1.1, (stretchedHomeo fA heA_fix PA q).1.2) =
        (stretchedHomeo f he P (stretchedRestrictEquiv P heA hnot q).1).1
      rw [h_lhs, h_rhs]
      rfl

/-- In a $T_1$ space, $\pi^{-1}(\{e\})$ is closed and $sf$-invariant in `StretchedSpace P`. -/
theorem isClosedInvariant_stretchedProj_preimage_singleton {X : Type*} [TopologicalSpace X]
    [T1Space X] (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e) :
    IsClosedInvariant (stretchedHomeo f he P) (stretchedProj P ⁻¹' {e}) :=
  isClosedInvariant_stretchedProj_preimage f he P
    ⟨isClosed_singleton, by simp [Set.image_singleton, he]⟩

/-- Homeomorphism between the trivial suspension `TrivialStretchedSpace e` and the invariant
fiber $\pi^{-1}(\{e\}) \subseteq sX$. -/
def trivialStretchedEquivPreimage {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) :
    TrivialStretchedSpace e ≃ₜ ↥(stretchedProj P ⁻¹' {e}) where
  toFun q := ⟨⟨(q.1.1, q.2), mem_stretchedSet_of_eq_fst P q.1.1 q.2 q.1.2⟩, q.1.2⟩
  invFun q := (⟨q.1.1.1, q.2⟩, q.1.1.2)
  left_inv q := by rcases q with ⟨⟨x, hx⟩, a⟩; rfl
  right_inv q := by rcases q with ⟨⟨⟨x, a⟩, hq⟩, hx⟩; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_snd.comp (continuous_subtype_val.comp
      continuous_subtype_val))
    exact Continuous.subtype_mk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _

/-- `trivialStretchedEquivPreimage` conjugates `trivialStretchedHomeo e` to the restriction of
`stretchedHomeo f he P` to $\pi^{-1}(\{e\})$. -/
theorem trivialStretchedEquivPreimage_conj {X : Type*} [TopologicalSpace X] [T1Space X]
    (f : X ≃ₜ X) {e : X} (he : f e = e) (P : ClopenPartition e)
    (q : TrivialStretchedSpace e) :
    trivialStretchedEquivPreimage P (trivialStretchedHomeo e q) =
      restrictHomeo (stretchedHomeo f he P)
        (isClosedInvariant_stretchedProj_preimage_singleton f he P).2
        (trivialStretchedEquivPreimage P q) := by
  apply Subtype.ext
  apply Subtype.ext
  rcases q with ⟨⟨x, hx⟩, a⟩
  simp only [mem_singleton_iff] at hx
  subst hx
  exact (stretchedHomeo_apply_eq_fst f he P a).symm

end RemainingProperties

end Papers.arxiv_2606_01499
