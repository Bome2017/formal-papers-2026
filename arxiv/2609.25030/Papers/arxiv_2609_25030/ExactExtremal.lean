module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import Papers.arxiv_2609_25030.CycleForcing
public import Papers.arxiv_2609_25030.Stability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Spectral Extremal Hypergraphs Without Long Berge Cycles

This module formalizes the proof of the main exact spectral extremal theorem and its asymptotic
corollaries from Sections 1 and 4 of Lihua Feng, Lu Lu, and Tingzeng Wu, *Spectral extremal
hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard Lean axioms.

For fixed uniformity `r ≥ 3`, forbidden cycle threshold `k ≥ 2 * r + 1`, and core size
`s = (k - 1) / 2`, we combine connected-component reduction, hereditary linear sparsity,
quantitative Perron-vector stability, cycle-forcing bounds, and Rayleigh-quotient weight
comparisons to prove that for all sufficiently large `n`:

- when `k = 2 * s + 1`, every `n`-vertex Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H`
  satisfies `adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate r n s)`, with equality if and
  only if `H` is isomorphic to `oddCandidate r n s`;
- when `k = 2 * s + 2`, every `n`-vertex Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H`
  satisfies `adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate r n s)`, with equality if and
  only if `H` is isomorphic to `evenCandidate r n s`.

## Main declarations

- `Papers.arxiv_2609_25030.exists_threshold_main_extremal_odd`: exact spectral extremal theorem
  and uniqueness up to isomorphism in the odd parity case `k = 2 * s + 1`.
- `Papers.arxiv_2609_25030.exists_threshold_main_extremal_even`: exact spectral extremal theorem
  and uniqueness up to isomorphism in the even parity case `k = 2 * s + 2`.
- `Papers.arxiv_2609_25030.exists_threshold_main_extremal`: unified exact spectral extremal
  theorem for all `r ≥ 3` and `k ≥ 2 * r + 1`.
- `Papers.arxiv_2609_25030.spex_eq_oddCandidate_eventually`,
  `Papers.arxiv_2609_25030.spex_eq_evenCandidate_eventually`: eventual exactness of
  $\mathrm{spex}_r(n, k)$ on the candidate families.
- `Papers.arxiv_2609_25030.spex_asymptotic_intro`,
  `Papers.arxiv_2609_25030.spex_asymptotic_intro_isLittleO`: introductory asymptotic corollaries
  for $\mathrm{spex}_r(n, k)$.
- `Papers.arxiv_2609_25030.nonvacuous_exact_extremal_odd_three_seven`,
  `Papers.arxiv_2609_25030.nonvacuous_exact_extremal_even_three_eight`: concrete joint
  intended-domain non-vacuity checks in uniformity `r = 3` for `k = 7` and `k = 8`.

## Source correspondence

- Section 1, Theorem 1.1 and Section 4 (`SpectraForbiddenLong0819.tex`, lines 218–236, 1101–1290):
  `exists_threshold_main_extremal_odd`, `exists_threshold_main_extremal_even`,
  `exists_threshold_main_extremal`, `spex_eq_oddCandidate_eventually`,
  `spex_eq_evenCandidate_eventually`.
- Section 1, Corollary 1.2 and Section 4 (`SpectraForbiddenLong0819.tex`, lines 238–245,
  1292–1294): `spex_asymptotic_intro`, `spex_asymptotic_intro_isLittleO`.
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti
open scoped Asymptotics

/-! ### Candidate connectedness, strict separation, iterated monotonicity, and spanning lift -/

section CandidateHelpers

/-- For `2 ≤ r`, `r - 1 ≤ s`, and `s + 2 ≤ m`, `(evenCandidate r m s).toHypergraph` is
connected. -/
theorem evenCandidate_connected {r s m : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) (hsm : s + 2 ≤ m) :
    (evenCandidate r m s).toHypergraph.IsConnected := by
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hodd := (toHypergraph_isConnected_iff_primalGraph_connected _).mp
    (oddCandidate_connected hr hs (by omega : s < m))
  rw [toHypergraph_isConnected_iff_primalGraph_connected]
  refine ⟨fun u v ↦ (hodd.preconnected u v).mono fun a b hadj ↦ ?_⟩
  rcases UniformHypergraph.primalGraph_adj.mp hadj with ⟨hne_ab, e, he, ha, hb⟩
  exact UniformHypergraph.primalGraph_adj.mpr
    ⟨hne_ab, e, oddCandidate_edges_subset_evenCandidate r m s he, ha, hb⟩

/-- For `2 ≤ r`, `r - 1 ≤ s`, and `s + 2 ≤ n`, the even-case candidate strictly dominates the
odd-case candidate in adjacency spectral radius. -/
theorem adjSpectralRadius_oddCandidate_lt_evenCandidate {r s n : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) (hsn : s + 2 ≤ n) :
    adjSpectralRadius (oddCandidate r n s) < adjSpectralRadius (evenCandidate r n s) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let u₀ : Fin n := ⟨s, by omega⟩
  let v₀ : Fin n := ⟨s + 1, by omega⟩
  have hu₀ : u₀ ∉ coreFin n s := by simp [u₀]
  have hv₀ : v₀ ∉ coreFin n s := by simp [v₀]
  have huv₀ : u₀ ≠ v₀ := fun h ↦ by have := Fin.mk.inj h; omega
  let R₀ : Finset (Fin n) := coreFin n (r - 2)
  have hR₀ : R₀ ∈ (coreFin n s).powersetCard (r - 2) := mem_powersetCard.mpr
    ⟨fun i hi ↦ mem_coreFin_iff.mpr ((mem_coreFin_iff.mp hi).trans_le (by omega)),
      card_coreFin (by omega)⟩
  let e₀ : Finset (Fin n) := insert u₀ (insert v₀ R₀)
  have he₀_even : e₀ ∈ (evenCandidate r n s).edges := by
    rw [evenCandidate_eq_evenCandidateOn hr hsn, mem_evenCandidateOn_edges_iff]
    exact Or.inr ⟨R₀, hR₀, rfl⟩
  have he₀_not_odd : e₀ ∉ (oddCandidate r n s).edges := by
    rw [mem_oddCandidate_edges_iff]
    rintro ⟨_, hle1⟩
    have hsub : ({u₀, v₀} : Finset (Fin n)) ⊆ e₀ \ coreFin n s :=
      insert_subset (mem_sdiff.mpr ⟨mem_insert_self _ _, hu₀⟩)
        (singleton_subset_iff.mpr
          (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hv₀⟩))
    have h2 : 2 ≤ #(e₀ \ coreFin n s) := (card_pair huv₀).symm ▸ card_le_card hsub
    omega
  rw [adjSpectralRadius_apply, adjSpectralRadius_apply]
  exact UniformHypergraph.spectralRadius_lt_of_ssubset hr (evenCandidate_connected hr hs hsn)
    (ssubset_iff_of_subset (oddCandidate_edges_subset_evenCandidate r n s) |>.mpr
      ⟨e₀, he₀_even, he₀_not_odd⟩)

private lemma adjSpectralRadius_oddCandidate_lt_of_lt {r s m n : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) (hsm : s + 1 ≤ m) (hmn : m < n) :
    adjSpectralRadius (oddCandidate r m s) < adjSpectralRadius (oddCandidate r n s) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
  induction d with
  | zero => simpa using adjSpectralRadius_oddCandidate_strictMono hr hs hsm
  | succ d ih =>
    exact (ih (by omega)).trans (adjSpectralRadius_oddCandidate_strictMono hr hs (by omega))

private lemma adjSpectralRadius_oddCandidate_le_of_le {r s m n : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) (hsm : s + 1 ≤ m) (hmn : m ≤ n) :
    adjSpectralRadius (oddCandidate r m s) ≤ adjSpectralRadius (oddCandidate r n s) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (adjSpectralRadius_oddCandidate_lt_of_lt hr hs hsm hlt).le

private lemma adjSpectralRadius_evenCandidate_lt_of_lt {r s m n : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) (hsm : s + 2 ≤ m) (hmn : m < n) :
    adjSpectralRadius (evenCandidate r m s) < adjSpectralRadius (evenCandidate r n s) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
  induction d with
  | zero => simpa using adjSpectralRadius_evenCandidate_strictMono hr hs hsm
  | succ d ih =>
    exact (ih (by omega)).trans (adjSpectralRadius_evenCandidate_strictMono hr hs (by omega))

private lemma adjSpectralRadius_evenCandidate_le_of_le {r s m n : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) (hsm : s + 2 ≤ m) (hmn : m ≤ n) :
    adjSpectralRadius (evenCandidate r m s) ≤ adjSpectralRadius (evenCandidate r n s) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (adjSpectralRadius_evenCandidate_lt_of_lt hr hs hsm hlt).le

private def isoRestrictSubtypeOfCardEq {r n : ℕ} (H : UniformHypergraph r (Fin n))
    {U : Finset (Fin n)} (hU : #U = n) :
    H.Iso (H.restrictSubtype U) := by
  have hU_univ : U = univ := eq_of_subset_of_card_le (subset_univ U) (by rw [card_fin, hU])
  let e : U ≃ Fin n := Equiv.subtypeUnivEquiv fun i ↦ hU_univ ▸ mem_univ i
  refine (UniformHypergraph.Iso.symm
    { toEquiv := e
      mem_edges_iff := fun {f} _ ↦ ?_ })
  have hmap : f.map e.toEmbedding = f.map (Function.Embedding.subtype (· ∈ U)) :=
    congrArg f.map (by ext z; rfl)
  rw [hmap, UniformHypergraph.mem_restrictSubtype_edges_iff]

private lemma le_one_of_mem_unitSphereNonneg {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg r V) (v : V) :
    x v ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hp : 1 < x v ^ r := one_lt_pow₀ hgt (by omega)
  have hle : x v ^ r ≤ 1 :=
    (single_le_sum (fun u _ ↦ pow_nonneg (hx.1 u) r) (mem_univ v)).trans_eq hx.2
  linarith

private lemma adjSpectralRadius_le_linear_card {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    {V : Type*} [Fintype V] [Nonempty V] {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) :
    adjSpectralRadius H ≤ (r : ℝ) * ((k - 1).choose r : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, hx_sph, hx_eval, _, _⟩ := exists_perronVector_polyEval (by omega : 2 ≤ r) H
  have hsum_le : ∑ e ∈ H.edges, ∏ v ∈ e, x v ≤ (#H.edges : ℝ) := by
    calc ∑ e ∈ H.edges, ∏ v ∈ e, x v
        ≤ ∑ _e ∈ H.edges, (1 : ℝ) := sum_le_sum fun e _ ↦
            prod_le_one₀ (fun v _ ↦ hx_sph.1 v)
              (fun v _ ↦ le_one_of_mem_unitSphereNonneg (by omega) hx_sph v)
      _ = (#H.edges : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hsub : H.edges ⊆ (H.induce univ).edges := fun e he ↦
    UniformHypergraph.mem_induce_edges_iff.mpr ⟨he, subset_univ e⟩
  have hcard_edges : #H.edges ≤ (k - 1).choose r * Fintype.card V :=
    (card_le_card hsub).trans ((card_edges_induce_le_mul_card hr hrk hfree univ).trans_eq
      (by rw [card_univ]))
  rw [← hx_eval, polyEval_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) (by positivity)
  exact_mod_cast hcard_edges

private lemma eq_empty_of_sum_le_zero_of_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hpos : ∀ a ∈ s, 0 < f a) (hle : ∑ a ∈ s, f a ≤ 0) :
    s = ∅ := by
  by_contra hne
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
  have h1 : f a ≤ ∑ b ∈ s, f b := single_le_sum (fun b hb ↦ (hpos b hb).le) ha
  linarith [hpos a ha]

private lemma badExceptionalEdges_eq_empty_of_badVerts_eq_empty {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {S : Finset V}
    (hB : badVerts H S = ∅) :
    badExceptionalEdges H S = ∅ := by
  rw [badExceptionalEdges_def, filter_eq_empty_iff]
  intro e _
  simp [hB]

end CandidateHelpers

/-! ### Stability extraction on the dominant connected component -/

section DominantComponentSetup

private structure DominantComponentData (r s k n : ℕ) (H : UniformHypergraph r (Fin n)) where
  U : Finset (Fin n)
  hUne : U.Nonempty
  hm_ge : s + 2 ≤ #U
  hrad_eq : adjSpectralRadius (H.restrictSubtype U) = adjSpectralRadius H
  x : U → ℝ
  hx_sph : x ∈ Hypermatrix.unitSphereNonneg r U
  hx_eval : polyEval (H.restrictSubtype U) x = adjSpectralRadius H
  hx_pos : ∀ z : U, 0 < x z
  hx_le1 : ∀ z : U, x z ≤ 1
  S : Finset U
  hS : #S = s
  hG : s + 2 * r ≤ #(goodVerts (H.restrictSubtype U) S)
  ε₁ : ℝ
  c₀ : ℝ
  hη : ∀ z : U, z ∉ S → x z ≤ ε₁
  hc₀ : ∀ F ∈ S.powersetCard (r - 1), c₀ ≤ vertProd x F
  hη_lt : ε₁ < elemSymm (r - 2) S x
  hc₀_gap : 0 < c₀ -
    (((k - 1).choose r * (s + (if k = 2 * s + 1 then 1 else r - 1) + 1) : ℕ) : ℝ) * ε₁

private lemma exists_dominant_component_setup {r s k : ℕ} (hr : 3 ≤ r) (hs : r ≤ s)
    (hk : k = 2 * s + 1 ∨ k = 2 * s + 2) :
    ∃ n₀ : ℕ, s + 2 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ {H : UniformHypergraph r (Fin n)}, IsBergeLongCycleFree k H →
          adjSpectralRadius (oddCandidate r n s) ≤ adjSpectralRadius H →
          Nonempty (DominantComponentData r s k n H) := by
  have hs_eq : (k - 1) / 2 = s := by rcases hk with rfl | rfl <;> omega
  have hk_ge : 2 * r + 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrk : r + 3 ≤ k := by omega
  set q : ℕ := r - 1
  set p : ℝ := (q : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hp_pos : 0 < p := div_pos hq_pos hr_pos
  set L : ℝ := asympConst r s
  have hL_pos : 0 < L := asympConst_pos (by omega) (by omega)
  let K : ℕ := (k - 1).choose r * (s + (if k = 2 * s + 1 then 1 else r - 1) + 1)
  let α₀ : ℝ := (q : ℝ) / (2 * (r : ℝ) * (s : ℝ))
  have hα₀_pos : 0 < α₀ := by positivity
  let β₀ : ℝ := α₀ ^ ((1 : ℝ) / (r : ℝ))
  have hβ₀_pos : 0 < β₀ := Real.rpow_pos_of_pos hα₀_pos _
  have hβ₀_pow : β₀ ^ r = α₀ := by
    rw [← Real.rpow_natCast β₀ r, ← Real.rpow_mul hα₀_pos.le,
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  let c₀ : ℝ := β₀ ^ q
  have hc₀_pos : 0 < c₀ := pow_pos hβ₀_pos q
  let c_r2 : ℝ := β₀ ^ (r - 2)
  have hc_r2_pos : 0 < c_r2 := pow_pos hβ₀_pos (r - 2)
  let ε₁ : ℝ := min (min α₀ (c₀ / (2 * ((K : ℝ) + 1)))) (min (c_r2 / 2) (1 / 4))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le_α₀ : ε₁ ≤ α₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_le_K : ε₁ ≤ c₀ / (2 * ((K : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_lt_cr2 : ε₁ < c_r2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hc_r2_pos)
  have hε₁_le_qtr : ε₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀_gap : 0 < c₀ - (K : ℝ) * ε₁ := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hK1 : (K : ℝ) * ε₁ ≤ ((K : ℝ) + 1) * ε₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hε₁_pos.le
    have hK2 : 2 * (((K : ℝ) + 1) * ε₁) ≤ c₀ := by
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp hε₁_le_K
      linarith
    linarith [hc₀_pos, hK1, hK2, mul_nonneg (by linarith : (0 : ℝ) ≤ (K : ℝ) + 1) hε₁_pos.le]
  obtain ⟨δ_stab, m₀_stab, hδ_stab, _, hstab⟩ :=
    exists_core_perron_stability hr hk_ge hε₁_pos
  let δ₁ : ℝ := min δ_stab (L / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_stab (half_pos hL_pos)
  have hL_sub_pos : L / 2 ≤ L - δ₁ := by
    have hle : δ₁ ≤ L / 2 := min_le_right _ _; linarith
  have hδ₁_le_stab : L - δ_stab ≤ L - δ₁ := by
    have hle : δ₁ ≤ δ_stab := min_le_left _ _; linarith
  obtain ⟨N₁, hN₁⟩ := oddCandidate_spectralRadius_ge_asymp (r := r) (s := s)
    (by omega) (by omega) hδ₁_pos
  let M_need : ℕ := max m₀_stab (4 * (s + r))
  let C_cap : ℝ := (r : ℝ) * ((k - 1).choose r : ℝ) * (M_need : ℝ)
  have h_atTop : Filter.Tendsto (fun n : ℕ ↦ (L / 2) * (n : ℝ) ^ p)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hL_pos)
      ((tendsto_rpow_atTop hp_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (h_atTop.eventually_gt_atTop C_cap)
  let n₀ : ℕ := max (max N₁ N₂) (s + 2)
  refine ⟨n₀, le_max_right _ _, fun {n} hn {H} hfree hrad_odd ↦ ?_⟩
  have hn_s2 : s + 2 ≤ n := (le_max_right _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨U, hUne, hconn, hrad_eq, _⟩ :=
    exists_connected_component_adjSpectralRadius_eq (by omega : 2 ≤ r) H
  let H_star : UniformHypergraph r U := H.restrictSubtype U
  have hne_U : Nonempty U := hUne.to_subtype
  have hfree_star : IsBergeLongCycleFree k H_star := hfree.restrictSubtype U
  set m : ℕ := #U
  have hcard_U : Fintype.card U = m := Fintype.card_coe U
  have hm_le_n : m ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  have hrad_lb_n : (L - δ₁) * (n : ℝ) ^ p ≤ adjSpectralRadius H_star :=
    (hN₁ n hn₁).trans (hrad_odd.trans hrad_eq.symm.le)
  have hm_gt_M : M_need < m := by
    by_contra hm_le
    push Not at hm_le
    have hlin := adjSpectralRadius_le_linear_card hr hrk hfree_star
    rw [hcard_U] at hlin
    have hcap_le : adjSpectralRadius H_star ≤ C_cap := hlin.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_le) (by positivity))
    have hnp_nn : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg n) p
    have hhalf_le : (L / 2) * (n : ℝ) ^ p ≤ (L - δ₁) * (n : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hL_sub_pos hnp_nn
    linarith [hN₂ n hn₂, hhalf_le, hrad_lb_n, hcap_le]
  have hm_stab : m₀_stab ≤ Fintype.card U := by
    rw [hcard_U]; exact (le_max_left _ _).trans hm_gt_M.le
  have hm_4sr : 4 * (s + r) ≤ m := (le_max_right _ _).trans hm_gt_M.le
  obtain ⟨x, hx_sph, hx_eval, _, hx_pos_conn⟩ :=
    exists_perronVector_polyEval (by omega : 2 ≤ r) H_star
  have hx_pos : ∀ z : U, 0 < x z := hx_pos_conn hconn
  have hx_le1 : ∀ z : U, x z ≤ 1 := le_one_of_mem_unitSphereNonneg (by omega) hx_sph
  have hrad_stab :
      (asympConst r ((k - 1) / 2) - δ_stab) * (Fintype.card U : ℝ) ^ p ≤
        adjSpectralRadius H_star := by
    rw [hs_eq, hcard_U]
    have hmp_le : (m : ℝ) ^ p ≤ (n : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_le_n) hp_pos.le
    calc (L - δ_stab) * (m : ℝ) ^ p
        ≤ (L - δ₁) * (m : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hδ₁_le_stab (Real.rpow_nonneg (Nat.cast_nonneg m) p)
      _ ≤ (L - δ₁) * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left hmp_le (by linarith [hL_pos, hL_sub_pos])
      _ ≤ adjSpectralRadius H_star := hrad_lb_n
  obtain ⟨S, hS_raw, _, hx_out, hx_core_raw, _, hbad_lt⟩ :=
    hstab hm_stab hfree_star hx_sph hx_eval hrad_stab
  have hS : #S = s := hS_raw.trans hs_eq
  have hx_core : ∀ v ∈ S, β₀ ≤ x v := fun v hv ↦ by
    have habs := hx_core_raw v hv
    rw [hs_eq] at habs
    have h2α : ((q : ℝ) / ((r : ℝ) * (s : ℝ))) = 2 * α₀ := by dsimp [α₀]; ring
    have hgt : α₀ < x v ^ r := by linarith [(abs_sub_lt_iff.mp habs).2, h2α, hε₁_le_α₀]
    have hpow_le : β₀ ^ r ≤ x v ^ r := (hβ₀_pow.trans_lt hgt).le
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hpow_le (pow_lt_pow_left₀ hlt (hx_sph.1 v) (by omega : r ≠ 0))
  have hc₀_le : ∀ F ∈ S.powersetCard q, c₀ ≤ vertProd x F := fun F hF ↦ by
    rcases mem_powersetCard.mp hF with ⟨hFS, hFq⟩
    rw [vertProd_apply]
    exact (by rw [prod_const, hFq] : c₀ = ∏ _ ∈ F, β₀).trans_le
      (prod_le_prod₀ (fun _ _ ↦ hβ₀_pos.le) fun v hv ↦ hx_core v (hFS hv))
  have hcr2_le : c_r2 ≤ elemSymm (r - 2) S x := by
    obtain ⟨R₀, hR₀S, hR₀c⟩ := exists_subset_card_eq (by omega : r - 2 ≤ #S)
    have hR₀_mem : R₀ ∈ S.powersetCard (r - 2) := mem_powersetCard.mpr ⟨hR₀S, hR₀c⟩
    have hprod : c_r2 ≤ ∏ v ∈ R₀, x v :=
      (by rw [prod_const, hR₀c] : c_r2 = ∏ _ ∈ R₀, β₀).trans_le
        (prod_le_prod₀ (fun _ _ ↦ hβ₀_pos.le) fun v hv ↦ hx_core v (hR₀S hv))
    rw [elemSymm_apply]
    exact hprod.trans (single_le_sum (f := fun R : Finset U ↦ ∏ v ∈ R, x v)
      (fun R _ ↦ prod_nonneg fun v _ ↦ hx_sph.1 v) hR₀_mem)
  have hbad4 : 4 * #(badVerts H_star S) < m := by
    rw [hcard_U] at hbad_lt
    have h1 : (#(badVerts H_star S) : ℝ) < (1 / 4 : ℝ) * (m : ℝ) := hbad_lt.trans_le
      (mul_le_mul_of_nonneg_right hε₁_le_qtr (Nat.cast_nonneg m))
    have h2 : (4 * #(badVerts H_star S) : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast h2
  have hpart : s + #(goodVerts H_star S) + #(badVerts H_star S) = m := by
    have hdisj : Disjoint S (goodVerts H_star S) :=
      disjoint_left.mpr fun z hzS hzG ↦ (mem_goodVerts_iff.mp hzG).1 hzS
    have htot := card_sdiff_add_card_eq_card (subset_univ (S ∪ goodVerts H_star S))
    rw [← badVerts_def, card_union_of_disjoint hdisj, hS, card_univ, hcard_U] at htot
    omega
  have hG_card : s + 2 * r ≤ #(goodVerts H_star S) := by omega
  exact ⟨{
    U := U
    hUne := hUne
    hm_ge := by omega
    hrad_eq := hrad_eq
    x := x
    hx_sph := hx_sph
    hx_eval := hx_eval.trans hrad_eq
    hx_pos := hx_pos
    hx_le1 := hx_le1
    S := S
    hS := hS
    hG := hG_card
    ε₁ := ε₁
    c₀ := c₀
    hη := fun z hz ↦ (hx_out z hz).le
    hc₀ := hc₀_le
    hη_lt := hε₁_lt_cr2.trans_le hcr2_le
    hc₀_gap := hc₀_gap }⟩

end DominantComponentSetup

/-! ### Exact extremal characterization on `Fin n` and general finite vertex types -/

section MainExtremalTheorems

private lemma exists_threshold_odd_iso_fin {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∃ n₀ : ℕ, s + 2 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ {H : UniformHypergraph r (Fin n)}, IsBergeLongCycleFree (2 * s + 1) H →
          adjSpectralRadius (oddCandidate r n s) ≤ adjSpectralRadius H →
          Nonempty (H.Iso (oddCandidate r n s)) := by
  obtain ⟨n₀, hn₀_s2, hsetup⟩ :=
    exists_dominant_component_setup hr hs (Or.inl rfl : 2 * s + 1 = 2 * s + 1 ∨ _)
  refine ⟨n₀, hn₀_s2, fun {n} hn {H} hfree hrad_ge ↦ ?_⟩
  obtain ⟨D⟩ := hsetup hn hfree hrad_ge
  set H_star : UniformHypergraph r D.U := H.restrictSubtype D.U
  have hne_U : Nonempty D.U := D.hUne.to_subtype
  have hfree_star : IsBergeLongCycleFree (2 * s + 1) H_star := hfree.restrictSubtype D.U
  set m : ℕ := #D.U
  have hm_ge : s + 2 ≤ m := D.hm_ge
  have hcard_U : Fintype.card D.U = m := Fintype.card_coe D.U
  have hm_le_n : m ≤ n := (card_le_univ D.U).trans_eq (Fintype.card_fin n)
  let T_odd : UniformHypergraph r D.U := oddCandidateOn r D.S
  let φ_cand : T_odd.Iso (oddCandidate r m s) := oddCandidateOnIso hcard_U D.S D.hS
  have hpoly_le : polyEval T_odd D.x ≤ polyEval H_star D.x := by
    calc polyEval T_odd D.x
        ≤ adjSpectralRadius T_odd := polyEval_le_adjSpectralRadius (by omega) T_odd D.hx_sph
      _ = adjSpectralRadius (oddCandidate r m s) := adjSpectralRadius_iso_eq (by omega) φ_cand
      _ ≤ adjSpectralRadius (oddCandidate r n s) :=
          adjSpectralRadius_oddCandidate_le_of_le (by omega) (by omega) (by omega) hm_le_n
      _ ≤ adjSpectralRadius H := hrad_ge
      _ = polyEval H_star D.x := D.hx_eval.symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff_le : (polyEval T_odd D.x - polyEval H_star D.x) / (r : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le
  have hgood_empty : allGoodExceptionalEdges H_star D.S = ∅ :=
    allGoodExceptionalEdges_eq_empty_of_odd hr hs hfree_star D.hS D.hG
  have hray := rayleigh_difference_odd (by omega : 1 ≤ r) H_star D.S D.x
  rw [hgood_empty, sum_empty, sub_zero] at hray
  have hmiss :=
    missing_base_weight_bound (H := H_star) (by omega : 1 ≤ r) (fun z ↦ (D.hx_pos z).le) D.hc₀
  have hbad_wt := bad_exceptional_weight_bound hr hs (Or.inl rfl) hfree_star D.hS D.hG
    (fun z ↦ (D.hx_pos z).le) D.hx_le1 D.hη
  let K : ℕ := (2 * s + 1 - 1).choose r *
    (s + (if 2 * s + 1 = 2 * s + 1 then 1 else r - 1) + 1)
  have hgap_pos : 0 < D.c₀ - (K : ℝ) * D.ε₁ := D.hc₀_gap
  have hbad_sum_le : (D.c₀ - (K : ℝ) * D.ε₁) * ∑ b ∈ badVerts H_star D.S, D.x b ≤ 0 := by
    have halg : (D.c₀ - (K : ℝ) * D.ε₁) * ∑ b ∈ badVerts H_star D.S, D.x b =
        D.c₀ * (∑ b ∈ badVerts H_star D.S, D.x b) -
          (K : ℝ) * D.ε₁ * ∑ b ∈ badVerts H_star D.S, D.x b := by ring
    linarith [halg, hmiss, hbad_wt, hray, hdiff_le]
  have hB_empty : badVerts H_star D.S = ∅ :=
    eq_empty_of_sum_le_zero_of_pos (fun b _ ↦ D.hx_pos b)
      (nonpos_of_mul_nonpos_right hbad_sum_le hgap_pos)
  have hbadE_empty : badExceptionalEdges H_star D.S = ∅ :=
    badExceptionalEdges_eq_empty_of_badVerts_eq_empty hB_empty
  have hsdiff_T_empty : T_odd.edges \ H_star.edges = ∅ := by
    rw [hbadE_empty, sum_empty, sub_zero] at hray
    exact eq_empty_of_sum_le_zero_of_pos (f := vertProd D.x)
      (fun e _ ↦ by rw [vertProd_apply]; exact prod_pos fun z _ ↦ D.hx_pos z)
      (by linarith [hray, hdiff_le])
  have hsdiff_H_empty : H_star.edges \ T_odd.edges = ∅ := by
    rw [← exceptionalEdges_def, exceptionalEdges_eq_union, hbadE_empty, hgood_empty, empty_union]
  have hH_eq_T : H_star = T_odd := by
    ext e
    exact ⟨fun he ↦ (sdiff_eq_empty_iff_subset.mp hsdiff_H_empty) he,
      fun he ↦ (sdiff_eq_empty_iff_subset.mp hsdiff_T_empty) he⟩
  let φ_star_m : H_star.Iso (oddCandidate r m s) := hH_eq_T ▸ φ_cand
  have hrad_m_eq : adjSpectralRadius H = adjSpectralRadius (oddCandidate r m s) :=
    D.hrad_eq.symm.trans (adjSpectralRadius_iso_eq (by omega) φ_star_m)
  have hm_eq_n : m = n := by
    rcases eq_or_lt_of_le hm_le_n with hEq | hlt
    · exact hEq
    · have hlt_rad := adjSpectralRadius_oddCandidate_lt_of_lt (r := r) (s := s)
        (by omega) (by omega) (by omega) hlt
      linarith [hlt_rad, hrad_ge, hrad_m_eq]
  have φ_U : H.Iso H_star := isoRestrictSubtypeOfCardEq H hm_eq_n
  let φ_star_n : H_star.Iso (oddCandidate r n s) :=
    hH_eq_T ▸ oddCandidateOnIso (hcard_U.trans hm_eq_n) D.S D.hS
  exact ⟨φ_U.trans φ_star_n⟩

private lemma exists_threshold_even_iso_fin {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∃ n₀ : ℕ, s + 2 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ {H : UniformHypergraph r (Fin n)}, IsBergeLongCycleFree (2 * s + 2) H →
          adjSpectralRadius (evenCandidate r n s) ≤ adjSpectralRadius H →
          Nonempty (H.Iso (evenCandidate r n s)) := by
  obtain ⟨n₀, hn₀_s2, hsetup⟩ :=
    exists_dominant_component_setup hr hs (Or.inr rfl : _ ∨ 2 * s + 2 = 2 * s + 2)
  refine ⟨n₀, hn₀_s2, fun {n} hn {H} hfree hrad_ge ↦ ?_⟩
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hrad_odd : adjSpectralRadius (oddCandidate r n s) ≤ adjSpectralRadius H :=
    (adjSpectralRadius_mono (by omega) (oddCandidate_edges_subset_evenCandidate r n s)).trans
      hrad_ge
  obtain ⟨D⟩ := hsetup hn hfree hrad_odd
  set H_star : UniformHypergraph r D.U := H.restrictSubtype D.U
  have hne_U : Nonempty D.U := D.hUne.to_subtype
  have hfree_star : IsBergeLongCycleFree (2 * s + 2) H_star := hfree.restrictSubtype D.U
  set m : ℕ := #D.U
  have hcard_U : Fintype.card D.U = m := Fintype.card_coe D.U
  have hm_le_n : m ≤ n := (card_le_univ D.U).trans_eq (Fintype.card_fin n)
  let P_set : Finset (Finset D.U) := (goodVerts H_star D.S).powersetCard 2
  have hG_star : s + 2 * r ≤ #(goodVerts H_star D.S) := D.hG
  have hP_ne : P_set.Nonempty := card_pos.mp (by
    rw [card_powersetCard]; exact Nat.choose_pos (by omega))
  obtain ⟨P_max, hP_mem, hP_max⟩ := exists_max_image P_set (vertProd D.x) hP_ne
  rcases mem_powersetCard.mp hP_mem with ⟨hP_sub, hP_card⟩
  rcases card_eq_two.mp hP_card with ⟨u, v, huv, rfl⟩
  have huG : u ∈ goodVerts H_star D.S := hP_sub (mem_insert_self u {v})
  have hvG : v ∈ goodVerts H_star D.S := hP_sub (mem_insert_of_mem (mem_singleton_self v))
  have huS : u ∉ D.S := (mem_goodVerts_iff.mp huG).1
  have hvS : v ∉ D.S := (mem_goodVerts_iff.mp hvG).1
  have hmax_uv : ∀ u' ∈ goodVerts H_star D.S, ∀ v' ∈ goodVerts H_star D.S,
      u' ≠ v' → D.x u' * D.x v' ≤ D.x u * D.x v := fun u' hu' v' hv' huv' ↦ by
    have hmem' : ({u', v'} : Finset D.U) ∈ P_set := mem_powersetCard.mpr
      ⟨insert_subset hu' (singleton_subset_iff.mpr hv'), card_pair huv'⟩
    have hle := hP_max {u', v'} hmem'
    rwa [vertProd_apply, vertProd_apply, prod_pair huv', prod_pair huv] at hle
  let T_even : UniformHypergraph r D.U := evenCandidateOn r (by omega) D.S huS hvS huv
  let φ_cand : T_even.Iso (evenCandidate r m s) :=
    evenCandidateOnIso hcard_U D.S D.hS huS hvS huv
  have hpoly_le : polyEval T_even D.x ≤ polyEval H_star D.x := by
    calc polyEval T_even D.x
        ≤ adjSpectralRadius T_even := polyEval_le_adjSpectralRadius (by omega) T_even D.hx_sph
      _ = adjSpectralRadius (evenCandidate r m s) := adjSpectralRadius_iso_eq (by omega) φ_cand
      _ ≤ adjSpectralRadius (evenCandidate r n s) :=
          adjSpectralRadius_evenCandidate_le_of_le (by omega) (by omega) D.hm_ge hm_le_n
      _ ≤ adjSpectralRadius H := hrad_ge
      _ = polyEval H_star D.x := D.hx_eval.symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff_le : (polyEval T_even D.x - polyEval H_star D.x) / (r : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le
  obtain ⟨hgood_le, hgood_eq_iff⟩ := good_exceptional_weight_comparison hr hs hfree_star D.hS
    D.hG D.hx_pos D.hx_le1 D.hη D.hη_lt hmax_uv
  have hray := rayleigh_difference_even (by omega : 2 ≤ r) H_star D.S huS hvS huv D.x
  have hmiss :=
    missing_base_weight_bound (H := H_star) (by omega : 1 ≤ r) (fun z ↦ (D.hx_pos z).le) D.hc₀
  have hbad_wt := bad_exceptional_weight_bound hr hs (Or.inr rfl) hfree_star D.hS D.hG
    (fun z ↦ (D.hx_pos z).le) D.hx_le1 D.hη
  let K : ℕ := (2 * s + 2 - 1).choose r *
    (s + (if 2 * s + 2 = 2 * s + 1 then 1 else r - 1) + 1)
  have hgap_pos : 0 < D.c₀ - (K : ℝ) * D.ε₁ := D.hc₀_gap
  have hbad_sum_le : (D.c₀ - (K : ℝ) * D.ε₁) * ∑ b ∈ badVerts H_star D.S, D.x b ≤ 0 := by
    have halg : (D.c₀ - (K : ℝ) * D.ε₁) * ∑ b ∈ badVerts H_star D.S, D.x b =
        D.c₀ * (∑ b ∈ badVerts H_star D.S, D.x b) -
          (K : ℝ) * D.ε₁ * ∑ b ∈ badVerts H_star D.S, D.x b := by ring
    linarith [halg, hmiss, hbad_wt, hgood_le, hray, hdiff_le]
  have hB_empty : badVerts H_star D.S = ∅ :=
    eq_empty_of_sum_le_zero_of_pos (fun b _ ↦ D.hx_pos b)
      (nonpos_of_mul_nonpos_right hbad_sum_le hgap_pos)
  have hbadE_empty : badExceptionalEdges H_star D.S = ∅ :=
    badExceptionalEdges_eq_empty_of_badVerts_eq_empty hB_empty
  rw [hbadE_empty, sum_empty, sub_zero] at hray
  have hmiss_nn : 0 ≤ ∑ e ∈ (oddCandidateOn r D.S).edges \ H_star.edges, vertProd D.x e :=
    sum_nonneg fun e _ ↦ by rw [vertProd_apply]; exact prod_nonneg fun z _ ↦ (D.hx_pos z).le
  have hsdiff_odd_empty : (oddCandidateOn r D.S).edges \ H_star.edges = ∅ :=
    eq_empty_of_sum_le_zero_of_pos (f := vertProd D.x)
      (fun e _ ↦ by rw [vertProd_apply]; exact prod_pos fun z _ ↦ D.hx_pos z)
      (by linarith [hray, hdiff_le, hgood_le])
  have hgood_eq : ∑ e ∈ allGoodExceptionalEdges H_star D.S, vertProd D.x e =
      D.x u * D.x v * elemSymm (r - 2) D.S D.x := by
    linarith [hray, hdiff_le, hgood_le, hmiss_nn]
  obtain ⟨u₀, hu₀G, v₀, hv₀G, huv₀, _, hallGood_eq⟩ := hgood_eq_iff.mp hgood_eq
  have hu₀S : u₀ ∉ D.S := (mem_goodVerts_iff.mp hu₀G).1
  have hv₀S : v₀ ∉ D.S := (mem_goodVerts_iff.mp hv₀G).1
  have hH_eq_even : H_star = evenCandidateOn r (by omega) D.S hu₀S hv₀S huv₀ := by
    have hsub_odd : (oddCandidateOn r D.S).edges ⊆ H_star.edges :=
      sdiff_eq_empty_iff_subset.mp hsdiff_odd_empty
    have hsdiff_H : H_star.edges \ (oddCandidateOn r D.S).edges =
        (D.S.powersetCard (r - 2)).image (fun R ↦ insert u₀ (insert v₀ R)) := by
      rw [← exceptionalEdges_def, exceptionalEdges_eq_union, hbadE_empty, empty_union,
        hallGood_eq]
    ext e
    rw [evenCandidateOn_def, ← hsdiff_H, union_sdiff_of_subset hsub_odd]
  let φ_star_m : H_star.Iso (evenCandidate r m s) :=
    hH_eq_even ▸ evenCandidateOnIso hcard_U D.S D.hS hu₀S hv₀S huv₀
  have hrad_m_eq : adjSpectralRadius H = adjSpectralRadius (evenCandidate r m s) :=
    D.hrad_eq.symm.trans (adjSpectralRadius_iso_eq (by omega) φ_star_m)
  have hm_eq_n : m = n := by
    rcases eq_or_lt_of_le hm_le_n with hEq | hlt
    · exact hEq
    · have hlt_rad := adjSpectralRadius_evenCandidate_lt_of_lt (r := r) (s := s)
        (by omega) (by omega) D.hm_ge hlt
      linarith [hlt_rad, hrad_ge, hrad_m_eq]
  have φ_U : H.Iso H_star := isoRestrictSubtypeOfCardEq H hm_eq_n
  let φ_star_n : H_star.Iso (evenCandidate r n s) :=
    hH_eq_even ▸ evenCandidateOnIso (hcard_U.trans hm_eq_n) D.S D.hS hu₀S hv₀S huv₀
  exact ⟨φ_U.trans φ_star_n⟩

/-- **Exact spectral extremal theorem (odd parity case `k = 2 * s + 1`)**: for fixed `3 ≤ r` and
`r ≤ s`, there exists `n₀ : ℕ` such that for every `n ≥ n₀` and every `n`-vertex
Berge-$C_{\ge 2s+1}$-free `r`-uniform hypergraph `H` on any finite vertex type `V`,
`adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate r n s)`, with equality if and only if `H`
is isomorphic to `oddCandidate r n s`. -/
theorem exists_threshold_main_extremal_odd.{u} {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] {n : ℕ},
      Fintype.card V = n → n₀ ≤ n →
      ∀ H : UniformHypergraph r V, IsBergeLongCycleFree (2 * s + 1) H →
        adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate r n s) ∧
        (adjSpectralRadius H = adjSpectralRadius (oddCandidate r n s) ↔
          Nonempty (H.Iso (oddCandidate r n s))) := by
  obtain ⟨n₀, _, hkey⟩ := exists_threshold_odd_iso_fin hr hs
  refine ⟨n₀, fun {V} _ {n} hcard hn H hfree ↦ ?_⟩
  obtain ⟨H_max, hfree_max, hspex_max⟩ := (isGreatest_spex r n (2 * s + 1)).1
  have hcand_le_spex : adjSpectralRadius (oddCandidate r n s) ≤ spex r n (2 * s + 1) :=
    adjSpectralRadius_le_spex (by omega) (Fintype.card_fin n)
      (isBergeLongCycleFree_oddCandidate r n s)
  obtain ⟨φ_max⟩ := hkey hn hfree_max (hcand_le_spex.trans_eq hspex_max)
  have hspex_eq : spex r n (2 * s + 1) = adjSpectralRadius (oddCandidate r n s) :=
    hspex_max.trans (adjSpectralRadius_iso_eq (by omega) φ_max)
  refine ⟨(adjSpectralRadius_le_spex (by omega) hcard hfree).trans_eq hspex_eq, ?_⟩
  constructor
  · intro hEq
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let φ₀ : H.Iso (H.mapEquiv e) := H.isoMapEquiv e
    have hfree' : IsBergeLongCycleFree (2 * s + 1) (H.mapEquiv e) :=
      (isBergeLongCycleFree_iso_iff φ₀).mp hfree
    have hrad' : adjSpectralRadius (oddCandidate r n s) ≤ adjSpectralRadius (H.mapEquiv e) :=
      (hEq.symm.trans (adjSpectralRadius_iso_eq (by omega) φ₀)).le
    obtain ⟨φ₁⟩ := hkey hn hfree' hrad'
    exact ⟨φ₀.trans φ₁⟩
  · rintro ⟨φ⟩
    exact adjSpectralRadius_iso_eq (by omega) φ

/-- **Exact spectral extremal theorem (even parity case `k = 2 * s + 2`)**: for fixed `3 ≤ r` and
`r ≤ s`, there exists `n₀ : ℕ` such that for every `n ≥ n₀` and every `n`-vertex
Berge-$C_{\ge 2s+2}$-free `r`-uniform hypergraph `H` on any finite vertex type `V`,
`adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate r n s)`, with equality if and only if `H`
is isomorphic to `evenCandidate r n s`. -/
theorem exists_threshold_main_extremal_even.{u} {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] {n : ℕ},
      Fintype.card V = n → n₀ ≤ n →
      ∀ H : UniformHypergraph r V, IsBergeLongCycleFree (2 * s + 2) H →
        adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate r n s) ∧
        (adjSpectralRadius H = adjSpectralRadius (evenCandidate r n s) ↔
          Nonempty (H.Iso (evenCandidate r n s))) := by
  obtain ⟨n₀, _, hkey⟩ := exists_threshold_even_iso_fin hr hs
  refine ⟨n₀, fun {V} _ {n} hcard hn H hfree ↦ ?_⟩
  obtain ⟨H_max, hfree_max, hspex_max⟩ := (isGreatest_spex r n (2 * s + 2)).1
  have hcand_le_spex : adjSpectralRadius (evenCandidate r n s) ≤ spex r n (2 * s + 2) :=
    adjSpectralRadius_le_spex (by omega) (Fintype.card_fin n)
      (isBergeLongCycleFree_evenCandidate r n s)
  obtain ⟨φ_max⟩ := hkey hn hfree_max (hcand_le_spex.trans_eq hspex_max)
  have hspex_eq : spex r n (2 * s + 2) = adjSpectralRadius (evenCandidate r n s) :=
    hspex_max.trans (adjSpectralRadius_iso_eq (by omega) φ_max)
  refine ⟨(adjSpectralRadius_le_spex (by omega) hcard hfree).trans_eq hspex_eq, ?_⟩
  constructor
  · intro hEq
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let φ₀ : H.Iso (H.mapEquiv e) := H.isoMapEquiv e
    have hfree' : IsBergeLongCycleFree (2 * s + 2) (H.mapEquiv e) :=
      (isBergeLongCycleFree_iso_iff φ₀).mp hfree
    have hrad' : adjSpectralRadius (evenCandidate r n s) ≤ adjSpectralRadius (H.mapEquiv e) :=
      (hEq.symm.trans (adjSpectralRadius_iso_eq (by omega) φ₀)).le
    obtain ⟨φ₁⟩ := hkey hn hfree' hrad'
    exact ⟨φ₀.trans φ₁⟩
  · rintro ⟨φ⟩
    exact adjSpectralRadius_iso_eq (by omega) φ

/-- **Main exact spectral extremal theorem**: for fixed `3 ≤ r`, `2 * r + 1 ≤ k`, and
`s := (k - 1) / 2`, there exists `n₀ : ℕ` such that for all `n ≥ n₀` and every `n`-vertex
Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H`:
- if `k = 2 * s + 1`, then `adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate r n s)`, with
  equality iff `Nonempty (H.Iso (oddCandidate r n s))`;
- if `k = 2 * s + 2`, then `adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate r n s)`, with
  equality iff `Nonempty (H.Iso (evenCandidate r n s))`. -/
theorem exists_threshold_main_extremal.{u} {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k) :
    let s := (k - 1) / 2
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] {n : ℕ},
      Fintype.card V = n → n₀ ≤ n →
      ∀ H : UniformHypergraph r V, IsBergeLongCycleFree k H →
        (k = 2 * s + 1 →
          adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate r n s) ∧
          (adjSpectralRadius H = adjSpectralRadius (oddCandidate r n s) ↔
            Nonempty (H.Iso (oddCandidate r n s)))) ∧
        (k = 2 * s + 2 →
          adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate r n s) ∧
          (adjSpectralRadius H = adjSpectralRadius (evenCandidate r n s) ↔
            Nonempty (H.Iso (evenCandidate r n s)))) := by
  dsimp only
  set s : ℕ := (k - 1) / 2
  have hs : r ≤ s := by omega
  obtain ⟨n₁, hn₁⟩ := exists_threshold_main_extremal_odd.{u} hr hs
  obtain ⟨n₂, hn₂⟩ := exists_threshold_main_extremal_even.{u} hr hs
  refine ⟨max n₁ n₂, fun hcard hn H hfree ↦ ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩⟩
  · exact hn₁ hcard ((le_max_left n₁ n₂).trans hn) H (hodd ▸ hfree)
  · exact hn₂ hcard ((le_max_right n₁ n₂).trans hn) H (heven ▸ hfree)

end MainExtremalTheorems

/-! ### Eventual exactness of `spex`, introductory asymptotics, and non-vacuity checks -/

section CorollariesAndWitnesses

/-- For `3 ≤ r` and `r ≤ s`, `spex r n (2 * s + 1)` eventually equals
`adjSpectralRadius (oddCandidate r n s)`. -/
theorem spex_eq_oddCandidate_eventually {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∀ᶠ n in Filter.atTop, spex r n (2 * s + 1) = adjSpectralRadius (oddCandidate r n s) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_main_extremal_odd.{0} hr hs
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨H_max, hfree_max, hspex_max⟩ := (isGreatest_spex r n (2 * s + 1)).1
  have hle : spex r n (2 * s + 1) ≤ adjSpectralRadius (oddCandidate r n s) :=
    hspex_max.trans_le (hn₀ (Fintype.card_fin n) hn H_max hfree_max).1
  have hge : adjSpectralRadius (oddCandidate r n s) ≤ spex r n (2 * s + 1) :=
    adjSpectralRadius_le_spex (by omega) (Fintype.card_fin n)
      (isBergeLongCycleFree_oddCandidate r n s)
  exact le_antisymm hle hge

/-- For `3 ≤ r` and `r ≤ s`, `spex r n (2 * s + 2)` eventually equals
`adjSpectralRadius (evenCandidate r n s)`. -/
theorem spex_eq_evenCandidate_eventually {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∀ᶠ n in Filter.atTop, spex r n (2 * s + 2) = adjSpectralRadius (evenCandidate r n s) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_main_extremal_even.{0} hr hs
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨H_max, hfree_max, hspex_max⟩ := (isGreatest_spex r n (2 * s + 2)).1
  have hle : spex r n (2 * s + 2) ≤ adjSpectralRadius (evenCandidate r n s) :=
    hspex_max.trans_le (hn₀ (Fintype.card_fin n) hn H_max hfree_max).1
  have hge : adjSpectralRadius (evenCandidate r n s) ≤ spex r n (2 * s + 2) :=
    adjSpectralRadius_le_spex (by omega) (Fintype.card_fin n)
      (isBergeLongCycleFree_evenCandidate r n s)
  exact le_antisymm hle hge

/-- Introductory asymptotic corollary for $\mathrm{spex}_r(n, k)$ (`3 ≤ r`, `2 * r + 1 ≤ k`),
deduced via the eventual exact extremal characterization on $\mathcal{S}_{n,s}^{(r)}$ and
$\mathcal{S}_{n,s}^{(r),+}$. -/
theorem spex_asymptotic_intro {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ spex r n k / (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)))
      Filter.atTop (nhds (asympConst r ((k - 1) / 2))) := by
  let s : ℕ := (k - 1) / 2
  have hs : r ≤ s := by omega
  rcases (by omega : k = 2 * s + 1 ∨ k = 2 * s + 2) with hk_odd | hk_even
  · rw [hk_odd, show (2 * s + 1 - 1) / 2 = s by omega]
    have hev := spex_eq_oddCandidate_eventually hr hs
    have hcand : Filter.Tendsto
        (fun n : ℕ ↦
          adjSpectralRadius (oddCandidate r n s) / (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)))
        Filter.atTop (nhds (asympConst r s)) := by
      have hsp := tendsto_spex_div_rpow (r := r) (k := 2 * s + 1) hr (by omega)
      rw [show (2 * s + 1 - 1) / 2 = s by omega] at hsp
      exact hsp.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn])
    exact hcand.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn])
  · rw [hk_even, show (2 * s + 2 - 1) / 2 = s by omega]
    have hev := spex_eq_evenCandidate_eventually hr hs
    have hcand : Filter.Tendsto
        (fun n : ℕ ↦
          adjSpectralRadius (evenCandidate r n s) / (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)))
        Filter.atTop (nhds (asympConst r s)) := by
      have hsp := tendsto_spex_div_rpow (r := r) (k := 2 * s + 2) hr (by omega)
      rw [show (2 * s + 2 - 1) / 2 = s by omega] at hsp
      exact hsp.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn])
    exact hcand.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn])

/-- Little-$o$ formulation of the introductory asymptotic corollary: for `3 ≤ r` and
`2 * r + 1 ≤ k`, `spex r n k - asympConst r ((k - 1) / 2) * n ^ ((r - 1) / r) =
o(n ^ ((r - 1) / r))` as `n → ∞`. -/
theorem spex_asymptotic_intro_isLittleO {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k) :
    (fun n : ℕ ↦ spex r n k -
        asympConst r ((k - 1) / 2) * (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) := by
  set p : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
  set c : ℝ := asympConst r ((k - 1) / 2)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub := (spex_asymptotic_intro hr hk).sub (tendsto_const_nhds (x := c))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [sub_div, mul_div_cancel_right₀ c (Real.rpow_pos_of_pos hn_pos p).ne']
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) p).ne'

/-- **Joint intended-domain non-vacuity (`r = 3`, `k = 7`, `s = 3`)**: there exists `n₀ : ℕ` such
that for every `n ≥ max n₀ 4`, the odd-case extremal `3`-uniform hypergraph
`oddCandidate 3 n 3` is Berge-$C_{\ge 7}$-free, connected, nonempty in hyperedges, has strictly
positive spectral radius, and uniquely maximizes `adjSpectralRadius` up to isomorphism among all
`n`-vertex Berge-$C_{\ge 7}$-free `3`-uniform hypergraphs. -/
theorem nonvacuous_exact_extremal_odd_three_seven.{u} :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, max n₀ 4 ≤ n →
      IsBergeLongCycleFree 7 (oddCandidate 3 n 3) ∧
      (oddCandidate 3 n 3).toHypergraph.IsConnected ∧
      0 < #(oddCandidate 3 n 3).edges ∧
      0 < adjSpectralRadius (oddCandidate 3 n 3) ∧
      ∀ {V : Type u} [Fintype V], Fintype.card V = n →
        ∀ H : UniformHypergraph 3 V, IsBergeLongCycleFree 7 H →
          adjSpectralRadius H ≤ adjSpectralRadius (oddCandidate 3 n 3) ∧
          (adjSpectralRadius H = adjSpectralRadius (oddCandidate 3 n 3) ↔
            Nonempty (H.Iso (oddCandidate 3 n 3))) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_main_extremal_odd.{u} (r := 3) (s := 3)
    (by decide) (by decide)
  refine ⟨n₀, fun {n} hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right n₀ 4).trans hn
  have hmem_core : coreFin n 3 ∈ (oddCandidate 3 n 3).edges := by
    rw [mem_oddCandidate_edges_iff, card_coreFin (by omega)]
    simp
  have hpos_rad : 0 < adjSpectralRadius (oddCandidate 3 n 3) := by
    have hge := oddCandidate_spectralRadius_ge_exact (r := 3) (s := 3) (n := n)
      (by decide) (by decide) (by omega)
    have hL : 0 < asympConst 3 3 := asympConst_pos (by decide) (by decide)
    have hrpow : 0 < ((n - 3 : ℕ) : ℝ) ^ (((3 - 1 : ℕ) : ℝ) / (3 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n - 3)) _
    exact (mul_pos hL hrpow).trans_le hge
  exact ⟨isBergeLongCycleFree_oddCandidate 3 n 3,
    oddCandidate_connected (by decide) (by decide) (by omega),
    card_pos.mpr ⟨coreFin n 3, hmem_core⟩,
    hpos_rad,
    fun hcard H hfree ↦ hn₀ hcard ((le_max_left n₀ 4).trans hn) H hfree⟩

/-- **Joint intended-domain non-vacuity (`r = 3`, `k = 8`, `s = 3`)**: there exists `n₀ : ℕ` such
that for every `n ≥ max n₀ 5`, the even-case extremal `3`-uniform hypergraph
`evenCandidate 3 n 3` is Berge-$C_{\ge 8}$-free, connected, strictly exceeds
`oddCandidate 3 n 3` in spectral radius, and uniquely maximizes `adjSpectralRadius` up to
isomorphism among all `n`-vertex Berge-$C_{\ge 8}$-free `3`-uniform hypergraphs. -/
theorem nonvacuous_exact_extremal_even_three_eight.{u} :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, max n₀ 5 ≤ n →
      IsBergeLongCycleFree 8 (evenCandidate 3 n 3) ∧
      (evenCandidate 3 n 3).toHypergraph.IsConnected ∧
      adjSpectralRadius (oddCandidate 3 n 3) < adjSpectralRadius (evenCandidate 3 n 3) ∧
      ∀ {V : Type u} [Fintype V], Fintype.card V = n →
        ∀ H : UniformHypergraph 3 V, IsBergeLongCycleFree 8 H →
          adjSpectralRadius H ≤ adjSpectralRadius (evenCandidate 3 n 3) ∧
          (adjSpectralRadius H = adjSpectralRadius (evenCandidate 3 n 3) ↔
            Nonempty (H.Iso (evenCandidate 3 n 3))) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_main_extremal_even.{u} (r := 3) (s := 3)
    (by decide) (by decide)
  refine ⟨n₀, fun {n} hn ↦ ?_⟩
  have hn5 : 5 ≤ n := (le_max_right n₀ 5).trans hn
  exact ⟨isBergeLongCycleFree_evenCandidate 3 n 3,
    evenCandidate_connected (by decide) (by decide) (by omega),
    adjSpectralRadius_oddCandidate_lt_evenCandidate (by decide) (by decide) (by omega),
    fun hcard H hfree ↦ hn₀ hcard ((le_max_left n₀ 5).trans hn) H hfree⟩

end CorollariesAndWitnesses

end Papers.arxiv_2609_25030
