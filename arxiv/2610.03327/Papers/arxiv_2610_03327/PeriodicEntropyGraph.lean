module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.KneadingDeterminant

import Mathlib.Data.Set.Countable

/-!
# Cylinder Image Convexity and Reset Graph for Alternating-Order Subshifts

This internal module supplies the finite-word reachability graph, cylinder-image convexity,
boundary-cylinder bound, greedy reset sequence, strongly connected component condensation, and
single-SCC segment cardinality bound used in `EntropyContinuityBase` to prove
`symEntropy_eq_of_periodic_subset`.

## Main declarations

* `Papers.arxiv_2610_03327.cylSet`, `imgInt`, `wordFinsetAt`: cylinder sets, cylinder images in
  `omegaSpace a b`, and allowed finite-word finsets.
* `Papers.arxiv_2610_03327.boundary_cyl_card_le_two`, `sccSeg_card_bound`: order-convexity bound
  of at most $2$ non-full boundary $k$-blocks and periodic-point word-count bound on an SCC.
* `Papers.arxiv_2610_03327.blockAt`, `subWordAt`, `greedyResets`, `scc_condense_partition`:
  greedy reset decomposition and SCC condensation of a $(q k)$-block.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 4.1–4.2 symbolic
  continuity preparation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Cylinder image convexity and boundary-word bound -/

/-- Cylinder subset of `X ⊆ ℕ → Sym` matching prefix word `v : Fin n → Sym`. -/
def cylSet (X : Set (ℕ → Sym)) {n : ℕ} (v : Fin n → Sym) : Set (ℕ → Sym) :=
  {x ∈ X | prefixWord x n = v}

@[simp] theorem mem_cylSet_iff {X : Set (ℕ → Sym)} {n : ℕ} {v : Fin n → Sym} {x : ℕ → Sym} :
    x ∈ cylSet X v ↔ x ∈ X ∧ prefixWord x n = v := by rfl

/-- Image under `shift n` of the `v`-cylinder in `omegaSpace a b`. -/
def imgInt (a b : ℕ → Sym) {n : ℕ} (v : Fin n → Sym) : Set (ℕ → Sym) :=
  shift n '' cylSet (omegaSpace a b) v

theorem mem_imgInt_iff {a b : ℕ → Sym} {n : ℕ} {v : Fin n → Sym} {y : ℕ → Sym} :
    y ∈ imgInt a b v ↔ prependWord v y ∈ omegaSpace a b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩
    rwa [← hpx, prependWord_prefixWord_shift]
  · intro hy
    exact ⟨prependWord v y, ⟨hy, prefixWord_prependWord v y⟩, shift_prependWord v y⟩

theorem isClosed_imgInt (a b : ℕ → Sym) {n : ℕ} (v : Fin n → Sym) :
    IsClosed (imgInt a b v) := by
  have heq : imgInt a b v = (prependWord v) ⁻¹' omegaSpace a b := by
    ext y; exact mem_imgInt_iff
  rw [heq]
  exact (isClosed_omegaSpace a b).preimage (continuous_prependWord v)

theorem imgInt_subset_omegaSpace (a b : ℕ → Sym) {n : ℕ} (v : Fin n → Sym) :
    imgInt a b v ⊆ omegaSpace a b := by
  rintro y ⟨x, ⟨hx, _⟩, rfl⟩
  exact mapsTo_shift_omegaSpace a b n hx

theorem cylSet_convex {X : Set (ℕ → Sym)} {k : ℕ} {w : Fin k → Sym}
    {x₁ x₂ z : ℕ → Sym} (hx₁ : x₁ ∈ cylSet X w) (hx₂ : x₂ ∈ cylSet X w) (hz : z ∈ X)
    (h1 : altLe x₁ z) (h2 : altLe z x₂) : z ∈ cylSet X w :=
  ⟨hz, (prefixWord_eq_of_altLe_of_prefixWord_eq h1 h2 (hx₁.2.trans hx₂.2.symm)).trans hx₁.2⟩

theorem imgInt_convex {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    ∀ {n : ℕ} (v : Fin n → Sym) {y₁ y₂ z : ℕ → Sym},
      y₁ ∈ imgInt a b v → y₂ ∈ imgInt a b v → z ∈ omegaSpace a b →
      altLe y₁ z → altLe z y₂ → z ∈ imgInt a b v
  | 0, v, y₁, y₂, z, _, _, hz, _, _ => by
    rw [mem_imgInt_iff, prependWord_zero]; exact hz
  | n + 1, v, y₁, y₂, z, hy₁, hy₂, hz, h1, h2 => by
    let s := v 0
    let v' : Fin n → Sym := fun i ↦ v i.succ
    have hv_eq : ∀ u : ℕ → Sym, prependWord v u = consSym s (prependWord v' u) := fun u ↦
      prependWord_succ_consSym v u
    rw [mem_imgInt_iff, hv_eq] at hy₁ hy₂ ⊢
    have hv'_1 : prependWord v' y₁ ∈ omegaSpace a b := by
      simpa only [shift_one_consSym] using mapsTo_shift_omegaSpace a b 1 hy₁
    have hv'_2 : prependWord v' y₂ ∈ omegaSpace a b := by
      simpa only [shift_one_consSym] using mapsTo_shift_omegaSpace a b 1 hy₂
    have hv'_z : prependWord v' z ∈ omegaSpace a b :=
      mem_imgInt_iff.mp (imgInt_convex ha0 hb0 v'
        (mem_imgInt_iff.mpr hv'_1) (mem_imgInt_iff.mpr hv'_2) hz h1 h2)
    cases hs : s with
    | one =>
      have h_1 := ((consSym_one_mem_omegaSpace_iff ha0 hb0 _).mp (hs ▸ hy₁)).2
      have h_2 := ((consSym_one_mem_omegaSpace_iff ha0 hb0 _).mp (hs ▸ hy₂)).2
      refine (consSym_one_mem_omegaSpace_iff ha0 hb0 _).mpr ⟨hv'_z, ?_⟩
      rcases Nat.even_or_odd n with he | ho
      · exact altLe_trans h_1 ((altLe_prependWord_iff_of_even he v' y₁ z).mpr h1)
      · exact altLe_trans h_2 ((altLe_prependWord_iff_of_odd ho v' y₂ z).mpr h2)
    | two =>
      have h_1 := ((consSym_two_mem_omegaSpace_iff ha0 hb0 _).mp (hs ▸ hy₁)).2
      have h_2 := ((consSym_two_mem_omegaSpace_iff ha0 hb0 _).mp (hs ▸ hy₂)).2
      refine (consSym_two_mem_omegaSpace_iff ha0 hb0 _).mpr ⟨hv'_z, ?_⟩
      rcases Nat.even_or_odd n with he | ho
      · exact altLe_trans ((altLe_prependWord_iff_of_even he v' z y₂).mpr h2) h_2
      · exact altLe_trans ((altLe_prependWord_iff_of_odd ho v' z y₁).mpr h1) h_1

theorem imgInt_eq_altIcc {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two)
    {n : ℕ} {v : Fin n → Sym} (hne : (cylSet (omegaSpace a b) v).Nonempty) :
    ∃ L R : ℕ → Sym, L ∈ omegaSpace a b ∧ R ∈ omegaSpace a b ∧
      imgInt a b v = {y ∈ omegaSpace a b | altLe L y ∧ altLe y R} := by
  have hne_img : (imgInt a b v).Nonempty := hne.image (shift n)
  have hcl_img : IsClosed (imgInt a b v) := isClosed_imgInt a b v
  obtain ⟨L, hL_mem, hL_min⟩ := exists_altMin_of_isClosed_nonempty hcl_img hne_img
  obtain ⟨R, hR_mem, hR_max⟩ := exists_altMax_of_isClosed_nonempty hcl_img hne_img
  refine ⟨L, R, imgInt_subset_omegaSpace a b v hL_mem, imgInt_subset_omegaSpace a b v hR_mem, ?_⟩
  ext y
  exact ⟨fun hy ↦ ⟨imgInt_subset_omegaSpace a b v hy, hL_min y hy, hR_max y hy⟩,
    fun ⟨hyX, hLy, hyR⟩ ↦ imgInt_convex ha0 hb0 v hL_mem hR_mem hyX hLy hyR⟩

theorem boundary_cyl_card_le_two {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two)
    {n k : ℕ} {v : Fin n → Sym} (hne : (cylSet (omegaSpace a b) v).Nonempty) :
    ∃ w₁ w₂ : Fin k → Sym, ∀ w : Fin k → Sym,
      (cylSet (omegaSpace a b) w ∩ imgInt a b v).Nonempty →
      ¬ (cylSet (omegaSpace a b) w ⊆ imgInt a b v) → w = w₁ ∨ w = w₂ := by
  obtain ⟨L, R, hLX, hRX, himg⟩ := imgInt_eq_altIcc ha0 hb0 hne
  refine ⟨prefixWord L k, prefixWord R k, fun w ⟨x, hxw, hxv⟩ hnsub ↦ ?_⟩
  rw [Set.not_subset] at hnsub
  obtain ⟨z, hzw, hzv⟩ := hnsub
  rw [himg, Set.mem_ofPred_eq] at hxv hzv
  have hnot_z : ¬ (altLe L z ∧ altLe z R) := fun h ↦ hzv ⟨hzw.1, h⟩
  rw [not_and_or, not_altLe_iff_altLt, not_altLe_iff_altLt] at hnot_z
  rcases hnot_z with hzL | hRz
  · left
    exact (cylSet_convex hzw hxw hLX (altLe_of_altLt hzL) hxv.2.1).2.symm
  · right
    exact (cylSet_convex hxw hzw hRX hxv.2.2 (altLe_of_altLt hRz)).2.symm

/-! ### 2. Allowed finite words, reachability graph, and SCC periodic-point bound -/

/-- Finset of length-`k` words occurring in `X ⊆ ℕ → Sym`. -/
noncomputable def wordFinsetAt (X : Set (ℕ → Sym)) (k : ℕ) : Finset (Fin k → Sym) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ Dynamics.oneSidedWordSet X k

theorem mem_wordFinsetAt_iff {X : Set (ℕ → Sym)} {k : ℕ} {w : Fin k → Sym} :
    w ∈ wordFinsetAt X k ↔ w ∈ Dynamics.oneSidedWordSet X k := by
  classical simp [wordFinsetAt]

theorem card_wordFinsetAt {X : Set (ℕ → Sym)} (k : ℕ) :
    (wordFinsetAt X k).card = (Dynamics.oneSidedWordSet X k).ncard := by
  classical rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [wordFinsetAt]

theorem cylSet_nonempty_iff_mem_wordFinsetAt {X : Set (ℕ → Sym)} {k : ℕ}
    {w : Fin k → Sym} :
    (cylSet X w).Nonempty ↔ w ∈ wordFinsetAt X k := by
  rw [mem_wordFinsetAt_iff, Dynamics.mem_oneSidedWordSet_iff]
  refine ⟨fun ⟨x, hx, hpx⟩ ↦ ⟨x, hx, fun i ↦ congr_fun hpx i⟩,
    fun ⟨x, hx, hpx⟩ ↦ ⟨x, hx, funext hpx⟩⟩

theorem lt_mul_of_lt {i d k : ℕ} (hi : i < k) (hd : 1 ≤ d) : i < d * k :=
  hi.trans_le (Nat.le_mul_of_pos_left k hd)

theorem mul_add_lt_mul {t i q k : ℕ} (ht : t < q) (hi : i < k) :
    t * k + i < q * k := by
  calc t * k + i < t * k + k := Nat.add_lt_add_left hi _
    _ = (t + 1) * k := (Nat.succ_mul t k).symm
    _ ≤ q * k := Nat.mul_le_mul_right k ht

theorem add_lt_mul_of_sub {r t q k j : ℕ} (ht : t ≤ q)
    (hj : j < (t - r) * k) : r * k + j < q * k := by
  by_cases hrt : r ≤ t
  · calc r * k + j < r * k + (t - r) * k := Nat.add_lt_add_left hj _
      _ = t * k := by rw [← Nat.add_mul, Nat.add_sub_of_le hrt]
      _ ≤ q * k := Nat.mul_le_mul_right k ht
  · have hj0 : (t - r) * k = 0 := by rw [Nat.sub_eq_zero_of_le (not_le.mp hrt).le, zero_mul]
    exact (Nat.not_lt_zero j (hj0 ▸ hj)).elim

theorem shift_eq_iterate_one (m : ℕ) (x : ℕ → Sym) : shift m x = (shift 1)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext i
    simp only [Function.iterate_succ_apply', ← ih, shift_apply]
    congr 1; omega

private theorem cylSet_concat {m₁ m₂ : ℕ}
    (v₁ : Fin m₁ → Sym) (v₂ : Fin m₂ → Sym) :
    ∃ v : Fin (m₁ + m₂) → Sym,
      (∀ i : Fin m₁, v ⟨i.1, by omega⟩ = v₁ i) ∧
      (∀ j : Fin m₂, v ⟨m₁ + j.1, by omega⟩ = v₂ j) ∧
      (∀ y : ℕ → Sym, prependWord v y = prependWord v₁ (prependWord v₂ y)) := by
  let v : Fin (m₁ + m₂) → Sym := fun t ↦
    if ht : t.1 < m₁ then v₁ ⟨t.1, ht⟩ else v₂ ⟨t.1 - m₁, by omega⟩
  refine ⟨v, fun i ↦ by dsimp only [v]; rw [dite_eq_left i.2],
    fun j ↦ by dsimp only [v]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp; omega,
    fun y ↦ funext fun n ↦ ?_⟩
  by_cases hn1 : n < m₁
  · rw [prependWord_lt _ _ (by omega : n < m₁ + m₂), prependWord_lt _ _ hn1]
    dsimp only [v]; rw [dite_eq_left hn1]
  · by_cases hn2 : n < m₁ + m₂
    · rw [prependWord_lt _ _ hn2, prependWord_ge _ _ (not_lt.mp hn1),
        prependWord_lt _ _ (by omega : n - m₁ < m₂)]
      dsimp only [v]; rw [dite_eq_right hn1]
    · have hge : m₁ + m₂ ≤ n := not_lt.mp hn2
      rw [prependWord_ge _ _ hge, prependWord_ge _ _ (by omega : m₁ ≤ n),
        prependWord_ge _ _ (by omega : m₂ ≤ n - m₁), Nat.sub_sub]

/-- Single directed edge in the reset graph on allowed $k$-blocks of `omegaSpace a b`. -/
def reachStep (a b : ℕ → Sym) (k : ℕ) (w₀ w₁ : Fin k → Sym) : Prop :=
  w₀ ∈ wordFinsetAt (omegaSpace a b) k ∧ w₁ ∈ wordFinsetAt (omegaSpace a b) k ∧
    ∃ d : ℕ, ∃ hd : 1 ≤ d, ∃ v : Fin (d * k) → Sym,
      (cylSet (omegaSpace a b) v).Nonempty ∧
      (∀ i : Fin k, v ⟨i.1, lt_mul_of_lt i.2 hd⟩ = w₀ i) ∧
      cylSet (omegaSpace a b) w₁ ⊆ imgInt a b v

private theorem reachTrans_exists_word {a b : ℕ → Sym} {k : ℕ}
    {w₀ w₁ : Fin k → Sym} (h : Relation.ReflTransGen (reachStep a b k) w₀ w₁) :
    ∃ D : ℕ, ∃ π : Fin (D * k) → Sym,
      ∀ y : ℕ → Sym, y ∈ cylSet (omegaSpace a b) w₁ →
        prependWord π y ∈ cylSet (omegaSpace a b) w₀ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    let π₀ : Fin (0 * k) → Sym := fun t ↦ Fin.elim0 ⟨t.1, by simpa using t.2⟩
    refine ⟨0, π₀, fun y hy ↦ ?_⟩
    have hpre0 : prependWord π₀ y = y := by
      ext n
      have h0 : 0 * k ≤ n := by rw [zero_mul]; exact Nat.zero_le n
      rw [prependWord_ge π₀ y h0, zero_mul, Nat.sub_zero]
    rwa [hpre0]
  | head hstep _ ih =>
    rcases hstep with ⟨_, _, d, hd, v, _, hv0, hsub⟩
    obtain ⟨D, π, hπ⟩ := ih
    obtain ⟨w_cat, _, _, hpre⟩ := cylSet_concat v π
    have heq : (d + D) * k = d * k + D * k := by ring
    let π' : Fin ((d + D) * k) → Sym := fun t ↦ w_cat ⟨t.1, by omega⟩
    refine ⟨d + D, π', fun y hy ↦ ?_⟩
    have hpy : prependWord π y ∈ cylSet (omegaSpace a b) _ := hπ y hy
    have himg : prependWord π y ∈ imgInt a b v := hsub hpy
    rw [mem_imgInt_iff] at himg
    have hpre' : prependWord π' y = prependWord v (prependWord π y) := by
      rw [← hpre y]
      ext n
      by_cases hn : n < (d + D) * k
      · rw [prependWord_lt _ _ hn, prependWord_lt _ _ (by omega : n < d * k + D * k)]
      · rw [prependWord_ge _ _ (not_lt.mp hn),
          prependWord_ge _ _ (by omega : d * k + D * k ≤ n), heq]
    rw [hpre']
    refine ⟨himg, funext fun i ↦ ?_⟩
    rw [prefixWord_apply, prependWord_lt _ _ (lt_mul_of_lt i.2 (by omega))]
    exact hv0 i

theorem sccSeg_card_bound {a b₀ : ℕ → Sym} {Y : Set (ℕ → Sym)}
    (hper : ∀ p ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m p = p) →
      (∀ j : ℕ, shift j p ≠ b₀) → p ∈ Y)
    {k L q₀ : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hq₀ : 1 ≤ q₀ ∧ (∀ m ≥ 1, shift m b₀ = b₀ → shift q₀ b₀ = b₀))
    {w w' : Fin k → Sym} (hw : w ∈ wordFinsetAt (omegaSpace a b₀) k)
    (hreach : Relation.ReflTransGen (reachStep a b₀ k) w' w) :
    ({z : Fin (L * k) → Sym |
      (cylSet (omegaSpace a b₀) z).Nonempty ∧
      (∀ i : Fin k, z ⟨i.1, lt_mul_of_lt i.2 hL⟩ = w i) ∧
      cylSet (omegaSpace a b₀) w' ⊆ imgInt a b₀ z}).ncard ≤
      (Dynamics.oneSidedWordSet Y (L * k)).ncard + q₀ := by
  classical
  let X₀ := omegaSpace a b₀
  obtain ⟨D, π, hπ⟩ := reachTrans_exists_word hreach
  let S_set : Set (Fin (L * k) → Sym) := {z |
    (cylSet X₀ z).Nonempty ∧
    (∀ i : Fin k, z ⟨i.1, lt_mul_of_lt i.2 hL⟩ = w i) ∧
    cylSet X₀ w' ⊆ imgInt a b₀ z}
  let Bad : Finset (Fin (L * k) → Sym) :=
    (Finset.range q₀).image fun r ↦ prefixWord (shift r b₀) (L * k)
  have hsub : S_set ⊆ Dynamics.oneSidedWordSet Y (L * k) ∪ (Bad : Set (Fin (L * k) → Sym)) := by
    intro z ⟨_, hzw, hsub_w'⟩
    let m_per := (L + D) * k
    have hm_pos : 1 ≤ m_per := Nat.mul_pos (by omega) hk
    obtain ⟨w_cat, hw_z, _, hcat⟩ := cylSet_concat z π
    have heq_m : m_per = L * k + D * k := by ring
    let blk_cat : Fin m_per → Sym := fun t ↦ w_cat ⟨t.1, by omega⟩
    let p := periodicWord hm_pos blk_cat
    have hp_cat : prependWord blk_cat p = p := (periodicWord_eq_prependWord hm_pos blk_cat).symm
    have hp_step : ∀ y : ℕ → Sym, prependWord blk_cat y = prependWord z (prependWord π y) := by
      intro y; rw [← hcat y]; ext n
      by_cases hn : n < m_per
      · rw [prependWord_lt _ _ hn, prependWord_lt _ _ (by omega : n < L * k + D * k)]
      · rw [prependWord_ge _ _ (not_lt.mp hn),
          prependWord_ge _ _ (by omega : L * k + D * k ≤ n), heq_m]
    let Φ : (ℕ → Sym) → (ℕ → Sym) := fun y ↦ prependWord blk_cat y
    have hΦ_maps : MapsTo Φ (cylSet X₀ w) (cylSet X₀ w) := by
      intro y hy
      rw [show Φ y = prependWord z (prependWord π y) from hp_step y]
      have hπy : prependWord π y ∈ cylSet X₀ w' := hπ y hy
      have himg : prependWord z (prependWord π y) ∈ X₀ := mem_imgInt_iff.mp (hsub_w' hπy)
      refine ⟨himg, funext fun i ↦ ?_⟩
      rw [prefixWord_apply, prependWord_lt _ _ (lt_mul_of_lt i.2 hL)]
      exact hzw i
    obtain ⟨y₀, hy₀⟩ := cylSet_nonempty_iff_mem_wordFinsetAt.mpr hw
    have hiter_in : ∀ n : ℕ, Φ^[n] y₀ ∈ cylSet X₀ w := fun n ↦ hΦ_maps.iterate n hy₀
    have hpref_n : ∀ n : ℕ, prefixWord (Φ^[n] y₀) (n * m_per) =
        prefixWord p (n * m_per) := fun n ↦ by
      induction n with
      | zero => ext i; exact Fin.elim0 ⟨i.1, by simpa using i.2⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine prefixWord_eq_iff.mpr fun t ht ↦ ?_
        change prependWord blk_cat (Φ^[n] y₀) t = p t
        by_cases htm : t < m_per
        · rw [prependWord_lt _ _ htm]
          dsimp only [p]
          rw [periodicWord_apply]
          dsimp only [blk_cat]
          simp [Nat.mod_eq_of_lt htm]
        · have hge : m_per ≤ t := not_lt.mp htm
          rw [prependWord_ge _ _ hge]
          have hsub_lt : t - m_per < n * m_per := by rw [Nat.succ_mul] at ht; omega
          rw [prefixWord_eq_iff.mp ih (t - m_per) hsub_lt]
          conv_rhs => rw [← hp_cat, prependWord_ge _ _ hge]
    have htend : Tendsto (fun n : ℕ ↦ Φ^[n] y₀) atTop (𝓝 p) := by
      refine tendsto_pi_nhds.mpr fun t ↦ ?_
      rw [nhds_discrete, tendsto_pure]
      refine (eventually_ge_atTop (t + 1)).mono fun n hn ↦ ?_
      have ht_lt : t < n * m_per :=
        (Nat.lt_succ_self t).trans_le (hn.trans (Nat.le_mul_of_pos_right n hm_pos))
      exact prefixWord_eq_iff.mp (hpref_n n) t ht_lt
    have hp_X₀ : p ∈ X₀ :=
      (isClosed_omegaSpace a b₀).mem_of_tendsto htend
        (Eventually.of_forall fun n ↦ (hiter_in n).1)
    have hp_per : shift m_per p = p := shift_periodicWord_self hm_pos blk_cat
    have hp_pref : prefixWord p (L * k) = z := by
      ext i
      have hi_m : i.1 < m_per := i.2.trans_le (Nat.mul_le_mul_right k (Nat.le_add_right L D))
      rw [prefixWord_apply]; dsimp only [p]; rw [periodicWord_apply]; dsimp only [blk_cat]
      simpa [Nat.mod_eq_of_lt hi_m] using hw_z i
    by_cases h_avoid : ∀ j : ℕ, shift j p ≠ b₀
    · left
      refine Dynamics.mem_oneSidedWordSet_iff.mpr
        ⟨p, hper p hp_X₀ ⟨m_per, hm_pos, hp_per⟩ h_avoid, fun i ↦ congr_fun hp_pref i⟩
    · right
      push Not at h_avoid
      obtain ⟨j, hj⟩ := h_avoid
      have hb₀_per : shift m_per b₀ = b₀ := by
        rw [← hj, ← shift_add, add_comm, shift_add, hp_per]
      have hq_per := hq₀.2 m_per hm_pos hb₀_per
      let s := (j + 1) * m_per - j
      have hj_le : j ≤ (j + 1) * m_per :=
        (Nat.le_succ j).trans (Nat.le_mul_of_pos_right _ hm_pos)
      have hjs : j + s = (j + 1) * m_per := Nat.add_sub_of_le hj_le
      have hp_eq : p = shift (s % q₀) b₀ := by
        rw [← shift_mod_of_shift_eq hq_per s, ← hj, ← shift_add, hjs]
        have hmul : ∀ t : ℕ, shift (t * m_per) p = p := fun t ↦ by
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.succ_mul, add_comm, shift_add, hp_per, iht]
        exact (hmul (j + 1)).symm
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨s % q₀, Finset.mem_range.mpr (Nat.mod_lt s hq₀.1), by rw [← hp_pref, hp_eq]⟩
  calc S_set.ncard
      ≤ (Dynamics.oneSidedWordSet Y (L * k) ∪ (Bad : Set (Fin (L * k) → Sym))).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).union (Finset.finite_toSet _))
    _ ≤ (Dynamics.oneSidedWordSet Y (L * k)).ncard + (Bad : Set (Fin (L * k) → Sym)).ncard :=
        Set.ncard_union_le _ _
    _ = (Dynamics.oneSidedWordSet Y (L * k)).ncard + Bad.card := by rw [Set.ncard_coe_finset]
    _ ≤ (Dynamics.oneSidedWordSet Y (L * k)).ncard + q₀ :=
        Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range q₀)) _

/-! ### 3. Block decomposition, greedy resets, and SCC condensation -/

/-- `t`-th block of length `k` inside a word `u : Fin (q * k) → Sym`. -/
def blockAt {k q : ℕ} (u : Fin (q * k) → Sym) (t : ℕ) (ht : t < q) : Fin k → Sym :=
  fun i ↦ u ⟨t * k + i.1, mul_add_lt_mul ht i.2⟩

theorem blockAt_def {k q : ℕ} (u : Fin (q * k) → Sym) (t : ℕ) (ht : t < q) :
    blockAt u t ht = fun i ↦ u ⟨t * k + i.1, mul_add_lt_mul ht i.2⟩ := by rfl

@[simp] theorem blockAt_apply {k q : ℕ} (u : Fin (q * k) → Sym) (t : ℕ) (ht : t < q)
    (i : Fin k) : blockAt u t ht i = u ⟨t * k + i.1, mul_add_lt_mul ht i.2⟩ := by rfl

theorem blockAt_congr {k q : ℕ} (u : Fin (q * k) → Sym) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < q) (ht₂ : t₂ < q) (h : t₁ = t₂) :
    blockAt u t₁ ht₁ = blockAt u t₂ ht₂ := by
  subst h; rfl

/-- Subword of length `(t - r) * k` spanning blocks `r, ..., t - 1` of `u`. -/
def subWordAt {k q : ℕ} (u : Fin (q * k) → Sym) (r t : ℕ) (ht : t ≤ q) :
    Fin ((t - r) * k) → Sym :=
  fun j ↦ u ⟨r * k + j.1, add_lt_mul_of_sub ht j.2⟩

theorem subWordAt_def {k q : ℕ} (u : Fin (q * k) → Sym) (r t : ℕ) (ht : t ≤ q) :
    subWordAt u r t ht = fun j ↦ u ⟨r * k + j.1, add_lt_mul_of_sub ht j.2⟩ := by rfl

@[simp] theorem subWordAt_apply {k q : ℕ} (u : Fin (q * k) → Sym) (r t : ℕ) (ht : t ≤ q)
    (j : Fin ((t - r) * k)) : subWordAt u r t ht j = u ⟨r * k + j.1, add_lt_mul_of_sub ht j.2⟩ := by
  rfl

theorem imgInt_subWordAt_congr {a b : ℕ → Sym} {k q : ℕ} (u : Fin (q * k) → Sym)
    {r₁ r₂ t₁ t₂ : ℕ} (ht₁ : t₁ ≤ q) (ht₂ : t₂ ≤ q) (hr : r₁ = r₂) (ht : t₁ = t₂) :
    imgInt a b (subWordAt u r₁ t₁ ht₁) = imgInt a b (subWordAt u r₂ t₂ ht₂) := by
  subst hr; subst ht; rfl

theorem subWordAt_mem_wordFinsetAt {X : Set (ℕ → Sym)} (hX_inv : MapsTo (shift 1) X X)
    {k q : ℕ} {u : Fin (q * k) → Sym} (hu : u ∈ wordFinsetAt X (q * k))
    (r : ℕ) {t : ℕ} (ht : t ≤ q) :
    subWordAt u r t ht ∈ wordFinsetAt X ((t - r) * k) := by
  rw [mem_wordFinsetAt_iff, Dynamics.mem_oneSidedWordSet_iff] at hu ⊢
  obtain ⟨x, hx, hxu⟩ := hu
  refine ⟨shift (r * k) x, shift_eq_iterate_one (r * k) x ▸ hX_inv.iterate (r * k) hx,
    fun j ↦ ?_⟩
  rw [shift_apply, hxu ⟨r * k + j.1, add_lt_mul_of_sub ht j.2⟩]; rfl

theorem blockAt_mem_wordFinsetAt {X : Set (ℕ → Sym)} (hX_inv : MapsTo (shift 1) X X)
    {k q : ℕ} {u : Fin (q * k) → Sym} (hu : u ∈ wordFinsetAt X (q * k))
    {t : ℕ} (ht : t < q) :
    blockAt u t ht ∈ wordFinsetAt X k := by
  rw [mem_wordFinsetAt_iff, Dynamics.mem_oneSidedWordSet_iff] at hu ⊢
  obtain ⟨x, hx, hxu⟩ := hu
  refine ⟨shift (t * k) x, shift_eq_iterate_one (t * k) x ▸ hX_inv.iterate (t * k) hx,
    fun i ↦ ?_⟩
  rw [shift_apply, hxu ⟨t * k + i.1, mul_add_lt_mul ht i.2⟩]; rfl

private theorem subWordAt_imgInt_trans {a b : ℕ → Sym} {k q : ℕ} (u : Fin (q * k) → Sym)
    {r s t : ℕ} (hrs : r < s) (hst : s < t) (ht : t ≤ q)
    (hs_reach : cylSet (omegaSpace a b) (blockAt u s (hst.trans_le ht)) ⊆
      imgInt a b (subWordAt u r s (hst.le.trans ht))) :
    imgInt a b (subWordAt u s t ht) ⊆ imgInt a b (subWordAt u r t ht) := by
  intro y hy
  rw [mem_imgInt_iff] at hy ⊢
  let x₂ := prependWord (subWordAt u s t ht) y
  have hx₂_blk : x₂ ∈ cylSet (omegaSpace a b) (blockAt u s (hst.trans_le ht)) := by
    refine ⟨hy, funext fun i ↦ ?_⟩
    rw [prefixWord_apply]
    dsimp only [x₂]
    rw [prependWord_lt _ _ (lt_mul_of_lt i.2 (Nat.sub_pos_of_lt hst))]
    dsimp [subWordAt, blockAt]
  have hx₂_img : x₂ ∈ imgInt a b (subWordAt u r s (hst.le.trans ht)) := hs_reach hx₂_blk
  rw [mem_imgInt_iff] at hx₂_img
  have heq : prependWord (subWordAt u r t ht) y =
      prependWord (subWordAt u r s (hst.le.trans ht)) x₂ := by
    ext n
    have hsplit : (s - r) * k + (t - s) * k = (t - r) * k := by
      rw [← Nat.add_mul, add_comm, Nat.sub_add_sub_cancel hst.le hrs.le]
    by_cases hn1 : n < (s - r) * k
    · rw [prependWord_lt _ _ (by omega : n < (t - r) * k), prependWord_lt _ _ hn1]
      dsimp [subWordAt]
    · by_cases hn2 : n < (t - r) * k
      · rw [prependWord_lt _ _ hn2, prependWord_ge _ _ (not_lt.mp hn1)]
        dsimp only [x₂]
        rw [prependWord_lt _ _ (by omega : n - (s - r) * k < (t - s) * k)]
        dsimp only [subWordAt]; congr 1; ext; dsimp
        have hsr : (s - r) * k + r * k = s * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hrs.le]
        omega
      · have h1 : (t - r) * k ≤ n := not_lt.mp hn2
        have h2 : (s - r) * k ≤ n := by omega
        rw [prependWord_ge _ _ h1, prependWord_ge _ _ h2]
        dsimp only [x₂]
        rw [prependWord_ge _ _ (by omega : (t - s) * k ≤ n - (s - r) * k), Nat.sub_sub]
        congr 1; omega
  rwa [heq]

private def greedyResetPred (a b : ℕ → Sym) (k q : ℕ) (u : Fin (q * k) → Sym)
    (r t : ℕ) : Prop :=
  r < t ∧ ∃ ht : t < q, cylSet (omegaSpace a b) (blockAt u t ht) ⊆
    imgInt a b (subWordAt u r t ht.le)

/-- Sequence of greedy full-cylinder reset block indices along `u : Fin (q * k) → Sym`. -/
noncomputable def greedyResets (a b : ℕ → Sym) (k q : ℕ) (u : Fin (q * k) → Sym) :
    ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    let r := greedyResets a b k q u n
    exact if h : ∃ t : ℕ, greedyResetPred a b k q u r t then Nat.find h else q

@[simp] theorem greedyResets_zero (a b : ℕ → Sym) (k q : ℕ) (u : Fin (q * k) → Sym) :
    greedyResets a b k q u 0 = 0 := by rfl

theorem greedyResets_spec {a b : ℕ → Sym} {k q : ℕ} (u : Fin (q * k) → Sym) (n : ℕ) :
    let r := greedyResets a b k q u n
    let r' := greedyResets a b k q u (n + 1)
    (r' = q ∧ ∀ t (ht : t < q), r < t →
      ¬ (cylSet (omegaSpace a b) (blockAt u t ht) ⊆ imgInt a b (subWordAt u r t ht.le))) ∨
    (∃ hr' : r' < q, r < r' ∧
      (cylSet (omegaSpace a b) (blockAt u r' hr') ⊆ imgInt a b (subWordAt u r r' hr'.le)) ∧
      ∀ t (ht : t < q), r < t → t < r' →
        ¬ (cylSet (omegaSpace a b) (blockAt u t ht) ⊆ imgInt a b (subWordAt u r t ht.le))) := by
  classical
  let r := greedyResets a b k q u n
  have hr'_def : greedyResets a b k q u (n + 1) =
      if h : ∃ t : ℕ, greedyResetPred a b k q u r t then Nat.find h else q := rfl
  by_cases hex : ∃ t : ℕ, greedyResetPred a b k q u r t
  · have hr'_eq : greedyResets a b k q u (n + 1) = Nat.find hex := by
      rw [hr'_def, dite_eq_left hex]
    obtain ⟨hr_lt, hr'_lt, hsub⟩ := Nat.find_spec hex
    have hgen : ∀ (x : ℕ), Nat.find hex = x → ∀ (hlt : x < q),
        cylSet (omegaSpace a b) (blockAt u x hlt) ⊆ imgInt a b (subWordAt u r x hlt.le) := by
      rintro _ rfl _; exact hsub
    right
    exact ⟨hr'_eq ▸ hr'_lt, hr'_eq ▸ hr_lt, hgen _ hr'_eq.symm (hr'_eq ▸ hr'_lt),
      fun t ht hrt htr' hbad ↦ Nat.find_min hex (hr'_eq ▸ htr') ⟨hrt, ht, hbad⟩⟩
  · have hr'_eq : greedyResets a b k q u (n + 1) = q := by rw [hr'_def, dite_eq_right hex]
    left
    exact ⟨hr'_eq, fun t ht hrt hbad ↦ hex ⟨t, hrt, ht, hbad⟩⟩

theorem greedyResets_hits_q {a b : ℕ → Sym} {k q : ℕ} (hq : 1 ≤ q)
    (u : Fin (q * k) → Sym) :
    ∃ s : ℕ, (∀ j ≤ s, greedyResets a b k q u j < q) ∧
      (∀ i j : ℕ, i < j → j ≤ s → greedyResets a b k q u i < greedyResets a b k q u j) ∧
      greedyResets a b k q u (s + 1) = q := by
  classical
  have hex : ∃ n : ℕ, greedyResets a b k q u (n + 1) = q := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ n : ℕ, greedyResets a b k q u n < q ∧
        greedyResets a b k q u n < greedyResets a b k q u (n + 1) := by
      intro n
      induction n with
      | zero =>
        rcases greedyResets_spec (a := a) (b := b) u 0 with ⟨hq0, _⟩ | ⟨_, h0, _, _⟩
        · exact (hnone 0 hq0).elim
        · exact ⟨hq, h0⟩
      | succ n _ =>
        rcases greedyResets_spec (a := a) (b := b) u (n + 1) with ⟨hqn, _⟩ | ⟨_, hn, _, _⟩
        · exact (hnone (n + 1) hqn).elim
        · exact ⟨(greedyResets_spec (a := a) (b := b) u n).elim
            (fun h ↦ (hnone n h.1).elim) (fun h ↦ h.1), hn⟩
    have hge : ∀ n : ℕ, n ≤ greedyResets a b k q u n := fun n ↦ by
      induction n with
      | zero => simp [greedyResets]
      | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hlt_all n).2)
    exact absurd ((hge q).trans_lt (hlt_all q).1) (lt_irrefl q)
  let s := Nat.find hex
  have hs_eq : greedyResets a b k q u (s + 1) = q := Nat.find_spec hex
  have hs_lt : ∀ j ≤ s, greedyResets a b k q u j < q := fun j hj ↦ by
    cases j with
    | zero => dsimp [greedyResets]; omega
    | succ m =>
      have hm_not : greedyResets a b k q u (m + 1) ≠ q := Nat.find_min hex (by omega)
      rcases greedyResets_spec (a := a) (b := b) u m with ⟨h1, _⟩ | ⟨hr', _, _, _⟩
      · exact (hm_not h1).elim
      · exact hr'
  have hs_mono : ∀ j < s, greedyResets a b k q u j < greedyResets a b k q u (j + 1) := by
    intro j hj
    have hj_not : greedyResets a b k q u (j + 1) ≠ q := Nat.find_min hex (by omega)
    rcases greedyResets_spec (a := a) (b := b) u j with ⟨h1, _⟩ | ⟨_, hlt, _, _⟩
    · exact (hj_not h1).elim
    · exact hlt
  have hstrict : ∀ i j : ℕ, i < j → j ≤ s →
      greedyResets a b k q u i < greedyResets a b k q u j := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    have hstep_d : ∀ d : ℕ, i + d + 1 ≤ s →
        greedyResets a b k q u i < greedyResets a b k q u (i + d + 1) := fun d ↦ by
      induction d with
      | zero => intro _; exact hs_mono i (by omega)
      | succ d ih =>
        intro hle
        exact (ih (by omega)).trans (hs_mono (i + d + 1) (by omega))
    exact hd ▸ hstep_d d (hd ▸ hj)
  exact ⟨s, hs_lt, hstrict, hs_eq⟩

/-- Mutual reachability (same strongly connected component) in the reset graph on `k`-blocks. -/
def sameSCC (a b : ℕ → Sym) (k : ℕ) (w₁ w₂ : Fin k → Sym) : Prop :=
  Relation.ReflTransGen (reachStep a b k) w₁ w₂ ∧
    Relation.ReflTransGen (reachStep a b k) w₂ w₁

theorem sameSCC_iff {a b : ℕ → Sym} {k : ℕ} {w₁ w₂ : Fin k → Sym} :
    sameSCC a b k w₁ w₂ ↔
      Relation.ReflTransGen (reachStep a b k) w₁ w₂ ∧
        Relation.ReflTransGen (reachStep a b k) w₂ w₁ := by rfl

private theorem not_sameSCC_of_strict_chain {a b : ℕ → Sym} {k : ℕ}
    {f : ℕ → Fin k → Sym} {N : ℕ}
    (hreach : ∀ i < N, Relation.ReflTransGen (reachStep a b k) (f i) (f (i + 1)))
    (hnot : ∀ i < N, ¬ sameSCC a b k (f i) (f (i + 1))) :
    ∀ i j : ℕ, i < j → j ≤ N → f i ≠ f j := by
  intro i j hij hjN heq
  have hchain : ∀ d m : ℕ, m + d ≤ N →
      Relation.ReflTransGen (reachStep a b k) (f m) (f (m + d)) := fun d ↦ by
    induction d with
    | zero => intro _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro m hm
      rw [← add_assoc]
      exact (ih m (by omega)).trans (hreach (m + d) (by omega))
  have h1 : Relation.ReflTransGen (reachStep a b k) (f i) (f (i + 1)) := hreach i (by omega)
  have h2 : Relation.ReflTransGen (reachStep a b k) (f (i + 1)) (f j) := by
    have := hchain (j - (i + 1)) (i + 1) (by omega)
    rwa [show i + 1 + (j - (i + 1)) = j by omega] at this
  rw [← heq] at h2
  exact hnot i (by omega) ⟨h1, h2⟩

theorem scc_interval_chain_imgInt {a b : ℕ → Sym} {k q s : ℕ}
    (u : Fin (q * k) → Sym)
    (hu : u ∈ wordFinsetAt (omegaSpace a b) (q * k))
    (hs_lt : ∀ j ≤ s, greedyResets a b k q u j < q)
    (hs_strict : ∀ i j : ℕ, i < j → j ≤ s →
      greedyResets a b k q u i < greedyResets a b k q u j)
    (hs_step : ∀ j (hj : j < s),
      cylSet (omegaSpace a b)
          (blockAt u (greedyResets a b k q u (j + 1)) (hs_lt (j + 1) (by omega))) ⊆
        imgInt a b (subWordAt u (greedyResets a b k q u j)
          (greedyResets a b k q u (j + 1)) (hs_lt (j + 1) (by omega)).le))
    {j₀ j₁ : ℕ} (hj : j₀ < j₁) (hj₁ : j₁ ≤ s) :
    let p := greedyResets a b k q u j₀
    let r := greedyResets a b k q u j₁
    p < r ∧
      cylSet (omegaSpace a b) (blockAt u r (hs_lt j₁ hj₁)) ⊆
        imgInt a b (subWordAt u p r (hs_lt j₁ hj₁).le) ∧
      Relation.ReflTransGen (reachStep a b k)
        (blockAt u p (hs_lt j₀ (hj.le.trans hj₁)))
        (blockAt u r (hs_lt j₁ hj₁)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
  induction d generalizing j₁ with
  | zero =>
    subst j₁
    have hlt_p := hs_strict j₀ (j₀ + 1) (Nat.lt_succ_self j₀) hj₁
    have hsub := hs_step j₀ (by omega)
    refine ⟨hlt_p, hsub, Relation.ReflTransGen.single ?_⟩
    have hX_inv := mapsTo_shift_omegaSpace a b 1
    refine ⟨blockAt_mem_wordFinsetAt hX_inv hu _, blockAt_mem_wordFinsetAt hX_inv hu _,
      greedyResets a b k q u (j₀ + 1) - greedyResets a b k q u j₀, by omega,
      subWordAt u _ _ (hs_lt (j₀ + 1) hj₁).le,
      cylSet_nonempty_iff_mem_wordFinsetAt.mpr (subWordAt_mem_wordFinsetAt hX_inv hu _ _),
      fun i ↦ ?_, hsub⟩
    dsimp [subWordAt, blockAt]
  | succ d ih =>
    have hj₁_eq : j₁ = (j₀ + d + 1) + 1 := by omega
    subst j₁
    let m := j₀ + d + 1
    have hj_mid : j₀ < m := by omega
    have hj_mid_le : m ≤ s := by omega
    obtain ⟨hlt₁, hsub₁, hreach₁⟩ := ih hj_mid hj_mid_le rfl
    have hlt₂ := hs_strict m (m + 1) (Nat.lt_succ_self m) hj₁
    have hsub₂ := hs_step m (by omega)
    have hsub_trans : imgInt a b (subWordAt u (greedyResets a b k q u m)
        (greedyResets a b k q u (m + 1)) (hs_lt (m + 1) hj₁).le) ⊆
        imgInt a b (subWordAt u (greedyResets a b k q u j₀)
          (greedyResets a b k q u (m + 1)) (hs_lt (m + 1) hj₁).le) :=
      subWordAt_imgInt_trans u hlt₁ hlt₂ (hs_lt (m + 1) hj₁).le hsub₁
    have hreach₂ : reachStep a b k
        (blockAt u (greedyResets a b k q u m) (hs_lt m hj_mid_le))
        (blockAt u (greedyResets a b k q u (m + 1)) (hs_lt (m + 1) hj₁)) := by
      have hX_inv := mapsTo_shift_omegaSpace a b 1
      refine ⟨blockAt_mem_wordFinsetAt hX_inv hu _, blockAt_mem_wordFinsetAt hX_inv hu _,
        greedyResets a b k q u (m + 1) - greedyResets a b k q u m, by omega,
        subWordAt u _ _ (hs_lt (m + 1) hj₁).le,
        cylSet_nonempty_iff_mem_wordFinsetAt.mpr (subWordAt_mem_wordFinsetAt hX_inv hu _ _),
        fun i ↦ ?_, hsub₂⟩
      dsimp [subWordAt, blockAt]
    exact ⟨hlt₁.trans hlt₂, hsub₂.trans hsub_trans, hreach₁.tail hreach₂⟩

/-- Two-choice map selecting among at most two non-full boundary $k$-blocks of `imgInt a b v`. -/
noncomputable def bdryChoices {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two)
    {k n : ℕ} (v : Fin n → Sym) : Fin 2 → Fin k → Sym := by
  classical
  exact if hne : (cylSet (omegaSpace a b) v).Nonempty then
    let spec := boundary_cyl_card_le_two (k := k) ha0 hb0 hne
    fun i ↦ if i.1 = 0 then spec.choose else spec.choose_spec.choose
  else fun _ ↦ (Classical.arbitrary (Fin k → Sym))

theorem mem_range_bdryChoices {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two)
    {k n : ℕ} {v : Fin n → Sym}
    (hne : (cylSet (omegaSpace a b) v).Nonempty) {w : Fin k → Sym}
    (hit : (cylSet (omegaSpace a b) w ∩ imgInt a b v).Nonempty)
    (hnsub : ¬ (cylSet (omegaSpace a b) w ⊆ imgInt a b v)) :
    ∃ i : Fin 2, bdryChoices ha0 hb0 v i = w := by
  classical
  dsimp only [bdryChoices]
  rw [dite_eq_left hne]
  have hspec := (boundary_cyl_card_le_two (k := k) ha0 hb0 hne).choose_spec.choose_spec w hit hnsub
  rcases hspec with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩

theorem scc_condense_partition {a b : ℕ → Sym} {k s M : ℕ}
    (f : ℕ → Fin k → Sym) (hf_mem : ∀ j ≤ s, f j ∈ wordFinsetAt (omegaSpace a b) k)
    (hM : (wordFinsetAt (omegaSpace a b) k).card = M)
    (hreach : ∀ i j : ℕ, i ≤ j → j ≤ s → Relation.ReflTransGen (reachStep a b k) (f i) (f j)) :
    ∃ c : ℕ, c < M ∧ ∃ p q : ℕ → ℕ,
      p 0 = 0 ∧ (∀ i ≤ c, p i ≤ q i ∧ q i ≤ s) ∧ q c = s ∧
      (∀ i < c, p (i + 1) = q i + 1) ∧
      (∀ i ≤ c, sameSCC a b k (f (p i)) (f (q i))) ∧
      (∀ i < c, ¬ sameSCC a b k (f (q i)) (f (p (i + 1)))) := by
  classical
  have hstep_run : ∀ j ≤ s, ∃ qj : ℕ, j ≤ qj ∧ qj ≤ s ∧
      sameSCC a b k (f j) (f qj) ∧
      (qj < s → ¬ sameSCC a b k (f qj) (f (qj + 1))) := by
    intro j hj
    let S := (Finset.range (s + 1)).filter fun m ↦ j ≤ m ∧ sameSCC a b k (f j) (f m)
    have hj_mem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), le_rfl, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.refl⟩
    let qj := S.max' ⟨j, hj_mem⟩
    have hqj_mem := S.max'_mem ⟨j, hj_mem⟩
    obtain ⟨hqj_range, hj_le, hsame⟩ := Finset.mem_filter.mp hqj_mem
    have hqj_lt_s1 : qj < s + 1 := Finset.mem_range.mp hqj_range
    refine ⟨qj, hj_le, by omega, hsame, fun hlt hbad ↦ ?_⟩
    have hsame_next : sameSCC a b k (f j) (f (qj + 1)) := ⟨hsame.1.trans hbad.1,
      hbad.2.trans hsame.2⟩
    have hnext_mem : qj + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hsame_next⟩
    have := S.le_max' (qj + 1) hnext_mem
    omega
  choose nextQ hnextQ_spec using hstep_run
  let p_seq : ℕ → ℕ := Nat.rec 0 fun _ cur ↦
    if h : cur ≤ s then nextQ cur h + 1 else s + 1
  have hp_mono : ∀ i : ℕ, (hi : p_seq i ≤ s) → p_seq i ≤ nextQ (p_seq i) hi ∧
      p_seq (i + 1) = nextQ (p_seq i) hi + 1 ∧ p_seq i < p_seq (i + 1) := by
    intro i hi
    have h1 := (hnextQ_spec (p_seq i) hi).1
    have h2 : p_seq (i + 1) = nextQ (p_seq i) hi + 1 := by simp [p_seq, hi]
    exact ⟨h1, h2, by omega⟩
  have hex_last : ∃ c : ℕ, ∃ hc : p_seq c ≤ s, nextQ (p_seq c) hc = s :=
      Classical.byContradiction fun hnone ↦ by
    push Not at hnone
    have hall : ∀ i : ℕ, ∃ hi : p_seq i ≤ s, nextQ (p_seq i) hi < s ∧
        p_seq i < p_seq (i + 1) := fun i ↦ by
      induction i with
      | zero =>
        have h0 : p_seq 0 ≤ s := by simp [p_seq]
        have hne := hnone 0 h0
        have hle := (hnextQ_spec (p_seq 0) h0).2.1
        exact ⟨h0, lt_of_le_of_ne hle hne, (hp_mono 0 h0).2.2⟩
      | succ i ih =>
        obtain ⟨hi, _, _⟩ := ih
        have hi1 : p_seq (i + 1) ≤ s := by have := (hp_mono i hi).2.1; omega
        have hne := hnone (i + 1) hi1
        have hle := (hnextQ_spec (p_seq (i + 1)) hi1).2.1
        exact ⟨hi1, lt_of_le_of_ne hle hne, (hp_mono (i + 1) hi1).2.2⟩
    have hge : ∀ i : ℕ, i ≤ p_seq i := fun i ↦ by
      induction i with
      | zero => simp [p_seq]
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hall i).2.2)
    obtain ⟨h_le, _, _⟩ := hall (s + 1)
    exact absurd ((hge (s + 1)).trans h_le) (by omega)
  let c := @Nat.find _ (Classical.decPred _) hex_last
  obtain ⟨_, hqc_eq⟩ := @Nat.find_spec _ (Classical.decPred _) hex_last
  have hp_le_c : ∀ i ≤ c, p_seq i ≤ s := fun i ↦ by
    induction i with
    | zero => intro _; simp [p_seq]
    | succ i ih =>
      intro hi
      have hic : i < c := by omega
      have hmin := @Nat.find_min _ (Classical.decPred _) hex_last i hic
      push Not at hmin
      have hi_le := ih (by omega)
      have hneq : nextQ (p_seq i) hi_le ≠ s := hmin hi_le
      have hlt : nextQ (p_seq i) hi_le < s :=
        lt_of_le_of_ne (hnextQ_spec (p_seq i) hi_le).2.1 hneq
      have := (hp_mono i hi_le).2.1
      omega
  let q_seq : ℕ → ℕ := fun i ↦ if h : i ≤ c then nextQ (p_seq i) (hp_le_c i h) else s
  have hq_eq : ∀ i (hi : i ≤ c), q_seq i = nextQ (p_seq i) (hp_le_c i hi) :=
    fun i hi ↦ dite_eq_left hi
  have hnot_scc : ∀ i < c, ¬ sameSCC a b k (f (q_seq i)) (f (q_seq (i + 1))) := by
    intro i hic ⟨hr1, hr2⟩
    have hi_le : i ≤ c := hic.le
    have hi1_le : i + 1 ≤ c := hic
    have hqi_lt : nextQ (p_seq i) (hp_le_c i hi_le) < s := by
      have hmin := @Nat.find_min _ (Classical.decPred _) hex_last i hic
      push Not at hmin
      exact lt_of_le_of_ne (hnextQ_spec (p_seq i) (hp_le_c i hi_le)).2.1 (hmin (hp_le_c i hi_le))
    have hp_next : p_seq (i + 1) = q_seq i + 1 := by
      rw [hq_eq i hi_le]; exact (hp_mono i (hp_le_c i hi_le)).2.1
    have hsame_p1_q1 : sameSCC a b k (f (p_seq (i + 1))) (f (q_seq (i + 1))) := by
      rw [hq_eq (i + 1) hi1_le]
      exact (hnextQ_spec (p_seq (i + 1)) (hp_le_c (i + 1) hi1_le)).2.2.1
    have h1 : Relation.ReflTransGen (reachStep a b k) (f (q_seq i)) (f (q_seq i + 1)) := by
      rw [← hp_next]
      exact hreach (q_seq i) (p_seq (i + 1)) (by omega) (hp_le_c (i + 1) hi1_le)
    have h2 : Relation.ReflTransGen (reachStep a b k) (f (q_seq i + 1)) (f (q_seq i)) := by
      rw [← hp_next]
      exact hsame_p1_q1.1.trans hr2
    have hbad := (hnextQ_spec (p_seq i) (hp_le_c i hi_le)).2.2.2 hqi_lt
    rw [← hq_eq i hi_le] at hbad
    exact hbad ⟨h1, h2⟩
  have hreach_q : ∀ i < c,
      Relation.ReflTransGen (reachStep a b k) (f (q_seq i)) (f (q_seq (i + 1))) := by
    intro i hic
    have hqi_le : q_seq i ≤ q_seq (i + 1) := by
      have hp1 := (hp_mono i (hp_le_c i hic.le)).2.1
      have h1 : q_seq i < p_seq (i + 1) := by rw [hq_eq i hic.le]; omega
      have h2 : p_seq (i + 1) ≤ q_seq (i + 1) := by
        rw [hq_eq (i + 1) hic]; exact (hnextQ_spec (p_seq (i + 1)) (hp_le_c (i + 1) hic)).1
      omega
    have hqs : q_seq (i + 1) ≤ s := by
      rw [hq_eq (i + 1) hic]; exact (hnextQ_spec (p_seq (i + 1)) (hp_le_c (i + 1) hic)).2.1
    exact hreach (q_seq i) (q_seq (i + 1)) hqi_le hqs
  have hinj : Function.Injective (fun i : Fin (c + 1) ↦ f (q_seq i.1)) := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (not_sameSCC_of_strict_chain hreach_q hnot_scc i.1 j.1 hlt (by omega) hij).elim
    · exact Fin.ext heq
    · exact (not_sameSCC_of_strict_chain hreach_q hnot_scc j.1 i.1 hgt (by omega) hij.symm).elim
  have hc_lt_M : c < M := by
    have hsub_W : Finset.image (fun i : Fin (c + 1) ↦ f (q_seq i.1)) Finset.univ ⊆
        wordFinsetAt (omegaSpace a b) k := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨i, _, rfl⟩ := hw
      have hqs : q_seq i.1 ≤ s := by
        rw [hq_eq i.1 (by omega)]; exact (hnextQ_spec (p_seq i.1) (hp_le_c i.1 (by omega))).2.1
      exact hf_mem (q_seq i.1) hqs
    have hcard_le : c + 1 ≤ M := by
      calc c + 1 = (Finset.univ : Finset (Fin (c + 1))).card := (Finset.card_fin _).symm
        _ = (Finset.image (fun i : Fin (c + 1) ↦ f (q_seq i.1)) Finset.univ).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (wordFinsetAt (omegaSpace a b) k).card := Finset.card_le_card hsub_W
        _ = M := hM
    omega
  refine ⟨c, hc_lt_M, p_seq, q_seq, by simp [p_seq], fun i hi ↦ ?_, ?_, fun i hic ↦ ?_,
    fun i hi ↦ ?_, fun i hic ↦ ?_⟩
  · rw [hq_eq i hi]
    exact ⟨(hnextQ_spec (p_seq i) (hp_le_c i hi)).1, (hnextQ_spec (p_seq i) (hp_le_c i hi)).2.1⟩
  · rw [hq_eq c le_rfl]; exact hqc_eq
  · rw [hq_eq i hic.le]; exact (hp_mono i (hp_le_c i hic.le)).2.1
  · rw [hq_eq i hi]; exact (hnextQ_spec (p_seq i) (hp_le_c i hi)).2.2.1
  · have hns := hnot_scc i hic
    have hsame_p1_q1 : sameSCC a b k (f (p_seq (i + 1))) (f (q_seq (i + 1))) := by
      rw [hq_eq (i + 1) hic]; exact (hnextQ_spec (p_seq (i + 1)) (hp_le_c (i + 1) hic)).2.2.1
    intro hbad
    exact hns ⟨hbad.1.trans hsame_p1_q1.1, hsame_p1_q1.2.trans hbad.2⟩

end Papers.arxiv_2610_03327
