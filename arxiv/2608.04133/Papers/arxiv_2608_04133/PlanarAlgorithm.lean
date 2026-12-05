module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Alexandros I. Papadopoulos,
   Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos,
   "Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing",
   arXiv:2608.04133 (v1), https://arxiv.org/abs/2608.04133. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_04133.PlanarSectors

/-!
# Fast Exact Planar Optimization Algorithm for SISO Systems (`arXiv:2608.04133v1`, Section 3.3)

Formalizes the sorted boundary angle list `Θ`, antipodal half-circle sector pairing, the exact
`O(K)`-evaluation planar optimization procedure (`Algorithm 2`), its global optimality and
structural admissibility guarantees, its specialization to the `K = 3` planar benchmark, and the
compiled-source `(mod π)` erratum analysis from Section 3.3 of Gkekas et al.,
"Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing"
(`arXiv:2608.04133v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_04133.sortedBoundaryAngles`,
  `Papers.arxiv_2608_04133.sortedBoundaryAngles_sorted`,
  `Papers.arxiv_2608_04133.mem_sortedBoundaryAngles_iff`,
  `Papers.arxiv_2608_04133.length_sortedBoundaryAngles_le`,
  `Papers.arxiv_2608_04133.length_sortedBoundaryAngles_eq_two_mul_iff`:
  strictly increasing list `Θ` of unique orthogonal boundary angles in `[0, 2π)` of length at most
  `2K` (with equality iff pairwise linearly independent).
* `Papers.arxiv_2608_04133.length_sortedBoundaryAngles_even`,
  `Papers.arxiv_2608_04133.sortedBoundaryAngles_half_add_pi`,
  `Papers.arxiv_2608_04133.inner_dirVec2D_ne_zero_on_sector_Ioo`,
  `Papers.arxiv_2608_04133.exists_sector_Ioo_covering`:
  antipodal pairing splitting `Θ` into two congruent halves separated by `π` and proving that
  every non-boundary angle in `[0, 2π)` or its antipode lies in one of the first `Θ.length / 2`
  open sector intervals.
* `Papers.arxiv_2608_04133.planarSectorMidpoint`,
  `Papers.arxiv_2608_04133.planarSectorDirections`,
  `Papers.arxiv_2608_04133.fastExactPlanarAlgorithm`,
  `Papers.arxiv_2608_04133.fastExactPlanarAlgorithm_eval_count`,
  `Papers.arxiv_2608_04133.fastExactPlanarAlgorithm_isStructurallyAdmissible`,
  `Papers.arxiv_2608_04133.fastExactPlanarAlgorithm_isBinaryMax`:
  exact planar sector-midpoint search algorithm evaluating `Θ.length / 2 ≤ K` configurations and
  returning a structurally admissible global norm maximizer.
* `Papers.arxiv_2608_04133.fastExactPlanarAlgorithm_fig1Vectors_isBinaryMax`:
  instantiation on the `K = 3` planar benchmark `fig1Vectors` with `3` sector evaluations.
* `Papers.arxiv_2608_04133.modPi`,
  `Papers.arxiv_2608_04133.buggyModPiPlanarAlgorithm`,
  `Papers.arxiv_2608_04133.erratum1_modPi_suboptimal`:
  literal `(mod π)` variant of `Algorithm 2` and explicit `K = 2` counterexample demonstrating
  suboptimality (`2 < 4`).

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`),
  Eqs. (14)–(15), and `Algorithm 2`: sorting and deduplicating boundary
  angles `Θ`, selecting sector midpoints `(Θ_j + Θ_{j+1}) / 2` over the first half of `Θ`, and
  maximizing the signed-sum Euclidean norm in `O(K)` candidate evaluations.

## Formalization Notes

* `main.tex` (`arXiv:2608.04133v1`), `Algorithm 2`
  (`\label{alg:plane}`, lines 359–360): appends `arg(a_k) ± π/2 (mod π)` instead of `(mod 2π)`,
  collapsing antipodal boundary rays and causing the half-list loop to miss optimal sectors.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

open scoped InnerProductSpace

/-! ### Sorted Unique Boundary Angles `Θ` -/

private theorem pairwise_lt_sort (s : Finset ℝ) : List.Pairwise (· < ·) (s.sort (· ≤ ·)) :=
  ((Finset.pairwise_sort s (· ≤ ·)).and
    (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup s (· ≤ ·)))).imp
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne

/-- Strictly increasing list `Θ` of unique orthogonal boundary angles in `[0, 2π)`. -/
noncomputable def sortedBoundaryAngles {K : ℕ} (a : Fin K → Point2D) : List ℝ :=
  (sectorBoundarySet a).sort (· ≤ ·)

theorem sortedBoundaryAngles_def {K : ℕ} (a : Fin K → Point2D) :
    sortedBoundaryAngles a = (sectorBoundarySet a).sort (· ≤ ·) :=
  rfl

/-- `sortedBoundaryAngles a` is strictly increasing. -/
theorem sortedBoundaryAngles_sorted {K : ℕ} (a : Fin K → Point2D) :
    List.Pairwise (· < ·) (sortedBoundaryAngles a) :=
  pairwise_lt_sort _

/-- Membership in `sortedBoundaryAngles a` coincides with membership in `sectorBoundarySet a`. -/
@[simp]
theorem mem_sortedBoundaryAngles_iff {K : ℕ} (a : Fin K → Point2D) (θ : ℝ) :
    θ ∈ sortedBoundaryAngles a ↔ θ ∈ sectorBoundarySet a :=
  Finset.mem_sort _

/-- The length of `sortedBoundaryAngles a` equals the cardinality of `sectorBoundarySet a`. -/
theorem length_sortedBoundaryAngles {K : ℕ} (a : Fin K → Point2D) :
    (sortedBoundaryAngles a).length = (sectorBoundarySet a).card :=
  Finset.length_sort _

/-- `sortedBoundaryAngles a` contains at most `2K` boundary angles. -/
theorem length_sortedBoundaryAngles_le {K : ℕ} (a : Fin K → Point2D) :
    (sortedBoundaryAngles a).length ≤ 2 * K := by
  rw [length_sortedBoundaryAngles]
  exact card_sectorBoundarySet_le a

/-- For nonzero planar vectors, `sortedBoundaryAngles a` has length `2K` if and only if the
vectors are pairwise linearly independent. -/
theorem length_sortedBoundaryAngles_eq_two_mul_iff {K : ℕ} {a : Fin K → Point2D}
    (ha : ∀ k, a k ≠ 0) :
    (sortedBoundaryAngles a).length = 2 * K ↔
      Pairwise fun i j ↦ LinearIndependent ℝ ![a i, a j] := by
  rw [length_sortedBoundaryAngles]
  exact card_sectorBoundarySet_eq_two_mul_iff ha

/-! ### Antipodal Half-Circle Pairing & Sector Interval Covering -/

private theorem mod2Pi_add_pi_of_mem_Ico_zero_pi {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) :
    mod2Pi (θ + Real.pi) = θ + Real.pi :=
  mod2Pi_eq_of_mem_Ico ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private theorem mod2Pi_add_pi_of_mem_Ico_pi_two_pi {θ : ℝ}
    (hθ : θ ∈ Set.Ico Real.pi (2 * Real.pi)) :
    mod2Pi (θ + Real.pi) = θ - Real.pi := by
  have hmem : θ - Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  rw [← mod2Pi_eq_of_mem_Ico hmem, mod2Pi_eq_mod2Pi_iff]
  exact ⟨-1, by push_cast; ring⟩

private noncomputable def lowerHalfBoundaryAngles {K : ℕ} (a : Fin K → Point2D) : Finset ℝ :=
  (sectorBoundarySet a).filter (· < Real.pi)

private noncomputable def upperHalfBoundaryAngles {K : ℕ} (a : Fin K → Point2D) : Finset ℝ :=
  (sectorBoundarySet a).filter (Real.pi ≤ ·)

private theorem mem_Ico_of_mem_sectorBoundarySet {K : ℕ} {a : Fin K → Point2D} {θ : ℝ}
    (hθ : θ ∈ sectorBoundarySet a) : θ ∈ Set.Ico 0 (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := (mem_sectorBoundarySet_iff a θ).mp hθ
  exact mem_Ico_of_mem_orthAnglePair hk

private theorem upperHalfBoundaryAngles_eq_image {K : ℕ} (a : Fin K → Point2D) :
    upperHalfBoundaryAngles a = (lowerHalfBoundaryAngles a).image (· + Real.pi) := by
  ext φ
  simp only [upperHalfBoundaryAngles, lowerHalfBoundaryAngles, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨hφ_mem, hpi_le⟩
    have hφ_Ico := mem_Ico_of_mem_sectorBoundarySet hφ_mem
    have hmod : mod2Pi (φ + Real.pi) = φ - Real.pi :=
      mod2Pi_add_pi_of_mem_Ico_pi_two_pi ⟨hpi_le, hφ_Ico.2⟩
    have hsub_mem : φ - Real.pi ∈ sectorBoundarySet a := by
      rw [← hmod]
      exact (sectorBoundarySet_antipodal a hφ_Ico).mp hφ_mem
    exact ⟨φ - Real.pi, ⟨hsub_mem, by linarith [hφ_Ico.2]⟩, sub_add_cancel φ Real.pi⟩
  · rintro ⟨θ, ⟨hθ_mem, hθ_lt⟩, rfl⟩
    have hθ_Ico := mem_Ico_of_mem_sectorBoundarySet hθ_mem
    have hmod : mod2Pi (θ + Real.pi) = θ + Real.pi :=
      mod2Pi_add_pi_of_mem_Ico_zero_pi ⟨hθ_Ico.1, hθ_lt⟩
    refine ⟨?_, by linarith [hθ_Ico.1]⟩
    rw [← hmod]
    exact (sectorBoundarySet_antipodal a hθ_Ico).mp hθ_mem

private theorem sortedBoundaryAngles_eq_append {K : ℕ} (a : Fin K → Point2D) :
    let L := (lowerHalfBoundaryAngles a).sort (· ≤ ·)
    sortedBoundaryAngles a = L ++ L.map (· + Real.pi) := by
  intro L
  have hL_sorted : List.Pairwise (· < ·) L := pairwise_lt_sort _
  have hR_sorted : List.Pairwise (· < ·) (L.map (· + Real.pi)) :=
    hL_sorted.map (· + Real.pi) fun _ _ h ↦ add_lt_add_left h Real.pi
  have hsep : ∀ x ∈ L, ∀ y ∈ L.map (· + Real.pi), x < y := by
    intro x hx y hy
    rw [Finset.mem_sort] at hx
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Finset.mem_sort] at hz
    have hx_lt : x < Real.pi := (Finset.mem_filter.mp hx).2
    have hz_ge : 0 ≤ z := (mem_Ico_of_mem_sectorBoundarySet (Finset.mem_filter.mp hz).1).1
    linarith
  have happ_sorted : List.Pairwise (· < ·) (L ++ L.map (· + Real.pi)) :=
    List.pairwise_append.mpr ⟨hL_sorted, hR_sorted, hsep⟩
  have hperm : (sortedBoundaryAngles a).Perm (L ++ L.map (· + Real.pi)) := by
    refine (List.perm_ext_iff_of_nodup (sortedBoundaryAngles_sorted a).nodup
      happ_sorted.nodup).mpr fun θ ↦ ?_
    rw [mem_sortedBoundaryAngles_iff, List.mem_append, List.mem_map]
    constructor
    · intro hθ
      by_cases hlt : θ < Real.pi
      · left
        rw [Finset.mem_sort]
        exact Finset.mem_filter.mpr ⟨hθ, hlt⟩
      · right
        have hup : θ ∈ upperHalfBoundaryAngles a := Finset.mem_filter.mpr ⟨hθ, not_lt.mp hlt⟩
        rw [upperHalfBoundaryAngles_eq_image, Finset.mem_image] at hup
        obtain ⟨z, hz, rfl⟩ := hup
        exact ⟨z, (Finset.mem_sort _).mpr hz, rfl⟩
    · rintro (h1 | ⟨z, hz, rfl⟩)
      · rw [Finset.mem_sort] at h1
        exact (Finset.mem_filter.mp h1).1
      · rw [Finset.mem_sort] at hz
        have hup : z + Real.pi ∈ upperHalfBoundaryAngles a := by
          rw [upperHalfBoundaryAngles_eq_image]
          exact Finset.mem_image_of_mem _ hz
        exact (Finset.mem_filter.mp hup).1
  exact hperm.eq_of_pairwise' ((sortedBoundaryAngles_sorted a).imp le_of_lt)
    (happ_sorted.imp le_of_lt)

/-- `sortedBoundaryAngles a` always has even length `2m`. -/
theorem length_sortedBoundaryAngles_even {K : ℕ} (a : Fin K → Point2D) :
    Even (sortedBoundaryAngles a).length := by
  rw [sortedBoundaryAngles_eq_append]
  simp only [List.length_append, List.length_map, ← two_mul]
  exact even_two_mul _

/-- For `0 < K`, the number of unique boundary angles is `2m` with `1 ≤ m ≤ K`. -/
theorem one_le_half_length_sortedBoundaryAngles {K : ℕ} (hK : 0 < K) (a : Fin K → Point2D) :
    1 ≤ (sortedBoundaryAngles a).length / 2 ∧ (sortedBoundaryAngles a).length / 2 ≤ K := by
  have hle : (sortedBoundaryAngles a).length ≤ 2 * K := length_sortedBoundaryAngles_le a
  have hne : (sectorBoundarySet a).Nonempty := by
    refine ⟨orthAnglePlus (a ⟨0, hK⟩), ?_⟩
    rw [mem_sectorBoundarySet_iff]
    exact ⟨⟨0, hK⟩, by simp [orthAnglePair_def]⟩
  have hpos : 0 < (sortedBoundaryAngles a).length := by
    rw [length_sortedBoundaryAngles]
    exact Finset.card_pos.mpr hne
  obtain ⟨m, hm⟩ := length_sortedBoundaryAngles_even a
  omega

/-- Each angle in the second half of `sortedBoundaryAngles a` equals the corresponding angle in
the first half shifted by `π`. -/
theorem sortedBoundaryAngles_half_add_pi {K : ℕ} (a : Fin K → Point2D) {j : ℕ}
    (hj : j < (sortedBoundaryAngles a).length / 2) :
    ∃ (hj1 : j < (sortedBoundaryAngles a).length)
      (hj2 : (sortedBoundaryAngles a).length / 2 + j < (sortedBoundaryAngles a).length),
      (sortedBoundaryAngles a)[(sortedBoundaryAngles a).length / 2 + j]'hj2 =
        (sortedBoundaryAngles a)[j]'hj1 + Real.pi := by
  have happ := sortedBoundaryAngles_eq_append a
  dsimp only at happ
  set L := (lowerHalfBoundaryAngles a).sort (· ≤ ·)
  have hlen : (sortedBoundaryAngles a).length = 2 * L.length := by
    rw [happ, List.length_append, List.length_map, two_mul]
  have hhalf : (L ++ L.map (· + Real.pi)).length / 2 = L.length := by
    simp only [List.length_append, List.length_map]
    omega
  have hjL : j < L.length := by omega
  have hj1 : j < (sortedBoundaryAngles a).length := by omega
  have hj2 : (sortedBoundaryAngles a).length / 2 + j < (sortedBoundaryAngles a).length := by omega
  refine ⟨hj1, hj2, ?_⟩
  simp only [happ, hhalf, List.getElem_append_left hjL,
    List.getElem_append_right (Nat.le_add_right L.length j),
    Nat.add_sub_cancel_left, List.getElem_map]

private theorem first_boundaryAngle_mem_Ico_zero_pi {K : ℕ} (hK : 0 < K) (a : Fin K → Point2D) :
    ∃ (h0 : 0 < (sortedBoundaryAngles a).length),
      (sortedBoundaryAngles a)[0]'h0 ∈ Set.Ico 0 Real.pi := by
  have happ := sortedBoundaryAngles_eq_append a
  dsimp only at happ
  set L := (lowerHalfBoundaryAngles a).sort (· ≤ ·)
  have hlen : (sortedBoundaryAngles a).length = 2 * L.length := by
    rw [happ, List.length_append, List.length_map, two_mul]
  obtain ⟨h1, _⟩ := one_le_half_length_sortedBoundaryAngles hK a
  have hL0 : 0 < L.length := by omega
  have h0 : 0 < (sortedBoundaryAngles a).length := by omega
  refine ⟨h0, ?_⟩
  have heq : (sortedBoundaryAngles a)[0]'h0 = L[0]'hL0 := by
    simp only [happ, List.getElem_append_left hL0]
  rw [heq]
  have hmem : L[0]'hL0 ∈ lowerHalfBoundaryAngles a :=
    (Finset.mem_sort _).mp (List.getElem_mem hL0)
  rw [lowerHalfBoundaryAngles, Finset.mem_filter] at hmem
  exact ⟨(mem_Ico_of_mem_sectorBoundarySet hmem.1).1, hmem.2⟩

/-- For any `0 < K` and `j < (sortedBoundaryAngles a).length / 2`, the open sector interval
`(Θ[j], Θ[j + 1])` lies in `(0, 2π)` and contains no boundary angles, so `⟪a k, dirVec2D θ⟫_ℝ ≠ 0`
for every `k` and every `θ ∈ (Θ[j], Θ[j + 1])`. -/
theorem inner_dirVec2D_ne_zero_on_sector_Ioo {K : ℕ} (hK : 0 < K) {a : Fin K → Point2D}
    (ha : ∀ k, a k ≠ 0) {j : ℕ} (hj : j < (sortedBoundaryAngles a).length / 2) :
    ∃ (hj' : j + 1 < (sortedBoundaryAngles a).length),
      (sortedBoundaryAngles a)[j] < (sortedBoundaryAngles a)[j + 1] ∧
      ∀ k : Fin K, ∀ θ ∈ Set.Ioo ((sortedBoundaryAngles a)[j]) ((sortedBoundaryAngles a)[j + 1]),
        ⟪a k, dirVec2D θ⟫_ℝ ≠ 0 := by
  obtain ⟨m, hm⟩ := length_sortedBoundaryAngles_even a
  have hj' : j + 1 < (sortedBoundaryAngles a).length := by omega
  have hget_lt :
      ∀ {p q : ℕ} (hp : p < (sortedBoundaryAngles a).length)
        (hq : q < (sortedBoundaryAngles a).length), p < q →
        (sortedBoundaryAngles a)[p]'hp < (sortedBoundaryAngles a)[q]'hq :=
    fun hp hq hpq ↦ List.pairwise_iff_getElem.mp (sortedBoundaryAngles_sorted a) _ _ hp hq hpq
  refine ⟨hj', hget_lt (by omega) hj' (Nat.lt_succ_self j), ?_⟩
  intro k θ hθ horth
  obtain ⟨h0, h0_Ico⟩ := first_boundaryAngle_mem_Ico_zero_pi hK a
  obtain ⟨_, hm_lt, hm_eq⟩ := sortedBoundaryAngles_half_add_pi a (j := 0) (by omega)
  simp only [Nat.add_zero] at hm_eq
  have h0_le_j : (sortedBoundaryAngles a)[0]'h0 ≤ (sortedBoundaryAngles a)[j] := by
    by_cases hj0 : j = 0
    · simp only [hj0, le_rfl]
    · exact le_of_lt (hget_lt h0 (by omega) (Nat.pos_of_ne_zero hj0))
  have hj1_le_m :
      (sortedBoundaryAngles a)[j + 1] ≤
        (sortedBoundaryAngles a)[(sortedBoundaryAngles a).length / 2]'hm_lt := by
    by_cases hjm : j + 1 = (sortedBoundaryAngles a).length / 2
    · simp only [hjm, le_rfl]
    · exact le_of_lt (hget_lt hj' hm_lt (by omega))
  have hθ_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by linarith [h0_Ico.1, h0_le_j, hθ.1],
      by linarith [h0_Ico.2, hm_eq, hj1_le_m, hθ.2]⟩
  have hmem_pair : θ ∈ orthAnglePair (a k) :=
    (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair (ha k) hθ_Ico).mp horth
  have hmem_list : θ ∈ sortedBoundaryAngles a := by
    rw [mem_sortedBoundaryAngles_iff, mem_sectorBoundarySet_iff]
    exact ⟨k, hmem_pair⟩
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem_list
  have hji : j < i := by
    by_contra hle
    have hil : i ≤ j := Nat.le_of_not_gt hle
    rcases lt_or_eq_of_le hil with hlt | rfl
    · linarith [hget_lt hi (by omega) hlt, hθ.1, hi_eq]
    · linarith [hθ.1, hi_eq]
  have hij1 : i < j + 1 := by
    by_contra hle
    have hj1l : j + 1 ≤ i := Nat.le_of_not_gt hle
    rcases lt_or_eq_of_le hj1l with hlt | rfl
    · linarith [hget_lt hj' hi hlt, hθ.2, hi_eq]
    · linarith [hθ.2, hi_eq]
  omega

private theorem exists_Ioo_of_sorted_mem_Ioo {Θ : List ℝ} (hsorted : List.Pairwise (· < ·) Θ) :
    ∀ {n : ℕ} (hn : n < Θ.length) {φ : ℝ},
      Θ[0] < φ → φ < Θ[n] →
      (∀ i ≤ n, ∀ (hi : i < Θ.length), φ ≠ Θ[i]'hi) →
      ∃ j < n, ∃ (hj : j + 1 < Θ.length), φ ∈ Set.Ioo (Θ[j]) (Θ[j + 1])
  | 0, _, _, hgt, hlt, _ => by linarith
  | n + 1, hn, φ, hgt, hlt, hne => by
    have hn' : n < Θ.length := Nat.lt_of_succ_lt hn
    have hne_n : φ ≠ Θ[n]'hn' := hne n (Nat.le_succ n) hn'
    rcases lt_or_gt_of_ne hne_n with hlt_n | hgt_n
    · obtain ⟨j, hj_lt, hj', hmem⟩ :=
        exists_Ioo_of_sorted_mem_Ioo hsorted hn' hgt hlt_n
          (fun i hi hi' ↦ hne i (Nat.le_succ_of_le hi) hi')
      exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj', hmem⟩
    · exact ⟨n, Nat.lt_succ_self n, hn, ⟨hgt_n, hlt⟩⟩

/-- Every non-boundary angle `ψ ∈ [0, 2π) \ sectorBoundarySet a` (when `0 < K`) either lies in
`(Θ[j], Θ[j + 1])` for some `j < Θ.length / 2`, or its antipodal angle `mod2Pi (ψ + π)` lies in
`(Θ[j], Θ[j + 1])` for some `j < Θ.length / 2`. -/
theorem exists_sector_Ioo_covering {K : ℕ} (hK : 0 < K) (a : Fin K → Point2D) {ψ : ℝ}
    (hψ_Ico : ψ ∈ Set.Ico 0 (2 * Real.pi)) (hψ_not : ψ ∉ sectorBoundarySet a) :
    ∃ j < (sortedBoundaryAngles a).length / 2, ∃ (hj : j + 1 < (sortedBoundaryAngles a).length),
      ψ ∈ Set.Ioo ((sortedBoundaryAngles a)[j]) ((sortedBoundaryAngles a)[j + 1]) ∨
        mod2Pi (ψ + Real.pi) ∈
          Set.Ioo ((sortedBoundaryAngles a)[j]) ((sortedBoundaryAngles a)[j + 1]) := by
  set Θ := sortedBoundaryAngles a
  set m := Θ.length / 2
  obtain ⟨h0, h0_Ico⟩ := first_boundaryAngle_mem_Ico_zero_pi hK a
  obtain ⟨_, hm_lt, hm_eq⟩ := sortedBoundaryAngles_half_add_pi a (j := 0) (by
    obtain ⟨h1, _⟩ := one_le_half_length_sortedBoundaryAngles hK a
    exact h1)
  simp only [Nat.add_zero] at hm_eq
  have hcover_half :
      ∀ {φ : ℝ}, φ ∈ Set.Ico (Θ[0]'h0) (Θ[0]'h0 + Real.pi) → φ ∉ sectorBoundarySet a →
        ∃ j < m, ∃ (hj : j + 1 < Θ.length), φ ∈ Set.Ioo (Θ[j]) (Θ[j + 1]) := by
    intro φ hφ_Ico hφ_not
    have hne_all : ∀ i ≤ m, ∀ (hi : i < Θ.length), φ ≠ Θ[i]'hi := by
      intro i _ hi heq
      apply hφ_not
      rw [← mem_sortedBoundaryAngles_iff, heq]
      exact List.getElem_mem hi
    have hgt0 : Θ[0]'h0 < φ := lt_of_le_of_ne hφ_Ico.1 (hne_all 0 (Nat.zero_le m) h0).symm
    have hltm : φ < Θ[m]'hm_lt := by linarith [hφ_Ico.2, hm_eq]
    exact exists_Ioo_of_sorted_mem_Ioo (sortedBoundaryAngles_sorted a) hm_lt hgt0 hltm hne_all
  have hanti_not : mod2Pi (ψ + Real.pi) ∉ sectorBoundarySet a := by
    intro hmem
    exact hψ_not ((sectorBoundarySet_antipodal a hψ_Ico).mpr hmem)
  by_cases hlt0 : ψ < Θ[0]'h0
  · have hmod : mod2Pi (ψ + Real.pi) = ψ + Real.pi :=
      mod2Pi_add_pi_of_mem_Ico_zero_pi ⟨hψ_Ico.1, lt_trans hlt0 h0_Ico.2⟩
    have hφ_Ico : mod2Pi (ψ + Real.pi) ∈ Set.Ico (Θ[0]'h0) (Θ[0]'h0 + Real.pi) := by
      rw [hmod]
      exact ⟨by linarith [h0_Ico.2, hψ_Ico.1], by linarith⟩
    obtain ⟨j, hj, hj', hmem⟩ := hcover_half hφ_Ico hanti_not
    exact ⟨j, hj, hj', Or.inr hmem⟩
  · have hge0 : Θ[0]'h0 ≤ ψ := not_lt.mp hlt0
    by_cases hltm : ψ < Θ[0]'h0 + Real.pi
    · obtain ⟨j, hj, hj', hmem⟩ := hcover_half ⟨hge0, hltm⟩ hψ_not
      exact ⟨j, hj, hj', Or.inl hmem⟩
    · have hgem : Θ[0]'h0 + Real.pi ≤ ψ := not_lt.mp hltm
      have hmod : mod2Pi (ψ + Real.pi) = ψ - Real.pi :=
        mod2Pi_add_pi_of_mem_Ico_pi_two_pi ⟨by linarith [h0_Ico.1], hψ_Ico.2⟩
      have hφ_Ico : mod2Pi (ψ + Real.pi) ∈ Set.Ico (Θ[0]'h0) (Θ[0]'h0 + Real.pi) := by
        rw [hmod]
        exact ⟨by linarith, by linarith [hψ_Ico.2, h0_Ico.1]⟩
      obtain ⟨j, hj, hj', hmem⟩ := hcover_half hφ_Ico hanti_not
      exact ⟨j, hj, hj', Or.inr hmem⟩

/-! ### Fast Exact Planar Optimization Algorithm (`Algorithm 2`) -/

/-- Midpoint polar angle `(Θ[j] + Θ[j + 1]) / 2` of the `j`-th open angular sector. -/
noncomputable def planarSectorMidpoint (Θ : List ℝ) (j : ℕ) (hj : j + 1 < Θ.length) : ℝ :=
  (Θ[j] + Θ[j + 1]) / 2

theorem planarSectorMidpoint_def (Θ : List ℝ) (j : ℕ) (hj : j + 1 < Θ.length) :
    planarSectorMidpoint Θ j hj = (Θ[j] + Θ[j + 1]) / 2 :=
  rfl

/-- Whenever `Θ[j] < Θ[j + 1]`, `planarSectorMidpoint Θ j hj` lies strictly inside
`(Θ[j], Θ[j + 1])`. -/
theorem planarSectorMidpoint_mem_Ioo {Θ : List ℝ} {j : ℕ} (hj : j + 1 < Θ.length)
    (hlt : Θ[j] < Θ[j + 1]) :
    planarSectorMidpoint Θ j hj ∈ Set.Ioo (Θ[j]) (Θ[j + 1]) := by
  rw [planarSectorMidpoint_def]
  exact ⟨by linarith, by linarith⟩

/-- List of `(sortedBoundaryAngles a).length / 2` unit sector-midpoint direction vectors
examined by the planar optimization algorithm. -/
noncomputable def planarSectorDirections {K : ℕ} (a : Fin K → Point2D) : List Point2D :=
  let Θ := sortedBoundaryAngles a
  (List.range (Θ.length / 2)).attach.map fun ⟨j, hj⟩ ↦
    have hj' : j + 1 < Θ.length := by
      have hlt : j < Θ.length / 2 := List.mem_range.mp hj
      omega
    dirVec2D (planarSectorMidpoint Θ j hj')

/-- Exact planar binary phase optimization algorithm iterating over the first half of the sorted
boundary angles `Θ` and selecting the sector-midpoint configuration maximizing `‖signedSum a ·‖`. -/
noncomputable def fastExactPlanarAlgorithm {K : ℕ} (a : Fin K → Point2D) : BinaryConfig K :=
  match planarSectorDirections a with
  | [] => fun _ ↦ 1
  | v₀ :: vs => vs.foldl (informedSamplingStep a) (inducedConfig a v₀)

/-- Number of sector candidate directions evaluated by `fastExactPlanarAlgorithm`. -/
theorem length_planarSectorDirections {K : ℕ} (a : Fin K → Point2D) :
    (planarSectorDirections a).length = (sortedBoundaryAngles a).length / 2 := by
  simp [planarSectorDirections]

/-- `fastExactPlanarAlgorithm` evaluates `(sortedBoundaryAngles a).length / 2 ≤ K` configurations,
and attains `K` evaluations if and only if the nonzero vectors `a k` are pairwise linearly
independent. -/
theorem fastExactPlanarAlgorithm_eval_count {K : ℕ} {a : Fin K → Point2D}
    (ha : ∀ k, a k ≠ 0) :
    (planarSectorDirections a).length ≤ K ∧
      ((planarSectorDirections a).length = K ↔
        Pairwise fun i j ↦ LinearIndependent ℝ ![a i, a j]) := by
  rw [length_planarSectorDirections]
  obtain ⟨m, hm⟩ := length_sortedBoundaryAngles_even a
  have hle : (sortedBoundaryAngles a).length ≤ 2 * K := length_sortedBoundaryAngles_le a
  refine ⟨by omega, ?_⟩
  rw [← length_sortedBoundaryAngles_eq_two_mul_iff ha]
  omega

private theorem norm_signedSum_le_foldl_step_left {K : ℕ} (a : Fin K → Point2D) :
    ∀ (l : List Point2D) (acc : BinaryConfig K),
      ‖signedSum a acc‖ ≤ ‖signedSum a (l.foldl (informedSamplingStep a) acc)‖
  | [], _ => le_rfl
  | v :: vs, acc =>
    (norm_signedSum_le_informedSamplingStep_left a acc v).trans
      (norm_signedSum_le_foldl_step_left a vs (informedSamplingStep a acc v))

private theorem norm_signedSum_le_foldl_step_mem {K : ℕ} (a : Fin K → Point2D) :
    ∀ (l : List Point2D) (acc : BinaryConfig K) {v : Point2D}, v ∈ l →
      ‖signedSum a (inducedConfig a v)‖ ≤ ‖signedSum a (l.foldl (informedSamplingStep a) acc)‖
  | [], _, _, hv => by cases hv
  | u :: us, acc, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact (norm_signedSum_le_informedSamplingStep_right a acc v).trans
        (norm_signedSum_le_foldl_step_left a us (informedSamplingStep a acc v))
    · exact norm_signedSum_le_foldl_step_mem a us (informedSamplingStep a acc u) hv'

private theorem foldl_step_isStructurallyAdmissible {K : ℕ} {a : Fin K → Point2D} :
    ∀ (l : List Point2D) (acc : BinaryConfig K),
      IsStructurallyAdmissible a acc →
      (∀ v ∈ l, ∀ k, ⟪a k, v⟫_ℝ ≠ 0) →
      IsStructurallyAdmissible a (l.foldl (informedSamplingStep a) acc)
  | [], _, hacc, _ => hacc
  | u :: us, acc, hacc, hl =>
    foldl_step_isStructurallyAdmissible us (informedSamplingStep a acc u)
      (informedSamplingStep_isStructurallyAdmissible hacc (hl u List.mem_cons_self))
      (fun v hv ↦ hl v (List.mem_cons_of_mem u hv))

private theorem norm_signedSum_le_fastExactPlanarAlgorithm_of_mem {K : ℕ}
    (a : Fin K → Point2D) {v : Point2D} (hv : v ∈ planarSectorDirections a) :
    ‖signedSum a (inducedConfig a v)‖ ≤ ‖signedSum a (fastExactPlanarAlgorithm a)‖ := by
  unfold fastExactPlanarAlgorithm
  cases hdirs : planarSectorDirections a with
  | nil =>
    rw [hdirs] at hv
    cases hv
  | cons v₀ vs =>
    rw [hdirs, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact norm_signedSum_le_foldl_step_left a vs (inducedConfig a v)
    · exact norm_signedSum_le_foldl_step_mem a vs (inducedConfig a v₀) hv'

/-- For any nonempty family of nonzero planar vectors, `fastExactPlanarAlgorithm a` returns a
structurally admissible binary configuration. -/
theorem fastExactPlanarAlgorithm_isStructurallyAdmissible {K : ℕ} (hK : 0 < K)
    {a : Fin K → Point2D} (ha : ∀ k, a k ≠ 0) :
    IsStructurallyAdmissible a (fastExactPlanarAlgorithm a) := by
  have hall_orth : ∀ v ∈ planarSectorDirections a, ∀ k, ⟪a k, v⟫_ℝ ≠ 0 := by
    intro v hv k
    simp only [planarSectorDirections, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    obtain ⟨hj', hlt, horth⟩ := inner_dirVec2D_ne_zero_on_sector_Ioo hK ha hj
    exact horth k _ (planarSectorMidpoint_mem_Ioo _ hlt)
  unfold fastExactPlanarAlgorithm
  cases hdirs : planarSectorDirections a with
  | nil =>
    have hlen : (planarSectorDirections a).length = 0 := by rw [hdirs]; rfl
    rw [length_planarSectorDirections] at hlen
    obtain ⟨h1, _⟩ := one_le_half_length_sortedBoundaryAngles hK a
    omega
  | cons v₀ vs =>
    have hv₀_mem : v₀ ∈ planarSectorDirections a := by rw [hdirs]; exact List.mem_cons_self
    refine foldl_step_isStructurallyAdmissible vs (inducedConfig a v₀)
      ⟨v₀, hall_orth v₀ hv₀_mem, rfl⟩ ?_
    intro v hv
    exact hall_orth v (by rw [hdirs]; exact List.mem_cons_of_mem v₀ hv)

/-- Global optimality of `fastExactPlanarAlgorithm`: for every family of nonzero planar vectors,
`fastExactPlanarAlgorithm a` maximizes `‖signedSum a ·‖` over `BinaryConfig K`. -/
theorem fastExactPlanarAlgorithm_isBinaryMax {K : ℕ} {a : Fin K → Point2D}
    (ha : ∀ k, a k ≠ 0) :
    IsBinaryMax a (fastExactPlanarAlgorithm a) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · intro y
    have hy : y = fastExactPlanarAlgorithm a := by
      funext i
      exact Fin.elim0 i
    rw [hy]
  · obtain ⟨xStar, hxStar⟩ := exists_isBinaryMax a
    set vStar := signedSum a xStar
    have hvStar_ne : vStar ≠ 0 := signedSum_ne_zero_of_isBinaryMax hK ha hxStar
    obtain ⟨hvStar_orth, hxStar_eq⟩ := lemma_essential_x ha hxStar
    set ψ := mod2Pi (polarAngle vStar)
    have hψ_Ico : ψ ∈ Set.Ico 0 (2 * Real.pi) := mod2Pi_mem_Ico _
    have hdir_eq : dirVec2D ψ = dirVec2D (polarAngle vStar) := dirVec2D_mod2Pi _
    have hψ_ind : inducedConfig a (dirVec2D ψ) = xStar := by
      rw [hdir_eq, ← inducedConfig_eq_dirVec2D_polarAngle a hvStar_ne, ← hxStar_eq]
    have hψ_orth : ∀ k, ⟪a k, dirVec2D ψ⟫_ℝ ≠ 0 := by
      intro k hk
      apply hvStar_orth k
      change ⟪a k, vStar⟫_ℝ = 0
      rw [eq_norm_smul_dirVec2D_polarAngle vStar, ← hdir_eq, inner_smul_right, hk, mul_zero]
    have hψ_not : ψ ∉ sectorBoundarySet a := by
      intro hmem
      obtain ⟨k, hk⟩ := (mem_sectorBoundarySet_iff a ψ).mp hmem
      exact hψ_orth k ((inner_dirVec2D_eq_zero_iff_mem_orthAnglePair (ha k) hψ_Ico).mpr hk)
    obtain ⟨j, hj, hj', hcov⟩ := exists_sector_Ioo_covering hK a hψ_Ico hψ_not
    obtain ⟨_, hlt, horth_Ioo⟩ := inner_dirVec2D_ne_zero_on_sector_Ioo hK ha hj
    set θMid := planarSectorMidpoint (sortedBoundaryAngles a) j hj'
    have hmid_Ioo :
        θMid ∈ Set.Ioo ((sortedBoundaryAngles a)[j]) ((sortedBoundaryAngles a)[j + 1]) :=
      planarSectorMidpoint_mem_Ioo hj' hlt
    have hdir_mem : dirVec2D θMid ∈ planarSectorDirections a := by
      simp only [planarSectorDirections, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, List.mem_range]
      exact ⟨j, hj, rfl⟩
    have hge_mid :
        ‖signedSum a (inducedConfig a (dirVec2D θMid))‖ ≤
          ‖signedSum a (fastExactPlanarAlgorithm a)‖ :=
      norm_signedSum_le_fastExactPlanarAlgorithm_of_mem a hdir_mem
    have hge_star : ‖signedSum a xStar‖ ≤ ‖signedSum a (fastExactPlanarAlgorithm a)‖ := by
      rcases hcov with hψ_in | hanti_in
      · have heq : inducedConfig a (dirVec2D θMid) = xStar := by
          rw [← hψ_ind]
          exact inducedConfig_dirVec2D_eq_on_Ioo a horth_Ioo hmid_Ioo hψ_in
        rwa [heq] at hge_mid
      · have heq1 :
            inducedConfig a (dirVec2D θMid) = inducedConfig a (dirVec2D (ψ + Real.pi)) := by
          rw [← dirVec2D_mod2Pi (ψ + Real.pi)]
          exact inducedConfig_dirVec2D_eq_on_Ioo a horth_Ioo hmid_Ioo hanti_in
        have heq2 :
            ‖signedSum a (inducedConfig a (dirVec2D θMid))‖ = ‖signedSum a xStar‖ := by
          rw [heq1, norm_signedSum_inducedConfig_dirVec2D_add_pi a hψ_orth, hψ_ind]
        rwa [heq2] at hge_mid
    intro y
    exact (hxStar y).trans hge_star

/-! ### Specialization to the `K = 3` Planar Benchmark -/

/-- On the `K = 3` benchmark `fig1Vectors`, `fastExactPlanarAlgorithm` evaluates `3` sectors and
returns a structurally admissible global maximizer. -/
theorem fastExactPlanarAlgorithm_fig1Vectors_isBinaryMax :
    (planarSectorDirections fig1Vectors).length = 3 ∧
      IsStructurallyAdmissible fig1Vectors (fastExactPlanarAlgorithm fig1Vectors) ∧
      IsBinaryMax fig1Vectors (fastExactPlanarAlgorithm fig1Vectors) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [length_planarSectorDirections, length_sortedBoundaryAngles,
      card_sectorBoundarySet_fig1Vectors]
  · exact fastExactPlanarAlgorithm_isStructurallyAdmissible (by decide) fig1Vectors_ne_zero
  · exact fastExactPlanarAlgorithm_isBinaryMax fig1Vectors_ne_zero

/-! ### Compiled-Source Erratum 1: `(mod π)` vs `(mod 2π)` Boundary Angles -/

/-- Principal angle representative in `[0, π)` modulo `π`. -/
noncomputable def modPi (θ : ℝ) : ℝ :=
  toIcoMod Real.pi_pos 0 θ

theorem modPi_def (θ : ℝ) : modPi θ = toIcoMod Real.pi_pos 0 θ :=
  rfl

private theorem modPi_eq_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) : modPi θ = θ :=
  (toIcoMod_eq_iff Real.pi_pos).mpr ⟨by simpa using hθ, 0, by simp⟩

private theorem modPi_eq_modPi_iff (θ₁ θ₂ : ℝ) :
    modPi θ₁ = modPi θ₂ ↔ ∃ n : ℤ, θ₂ - θ₁ = n * Real.pi := by
  simp only [modPi_def, toIcoMod_eq_toIcoMod, zsmul_eq_mul]

/-- Pair of orthogonal boundary angles reduced modulo `π` into `[0, π)`. -/
noncomputable def modPiOrthAnglePair (b : Point2D) : Finset ℝ :=
  {modPi (polarAngle b + Real.pi / 2), modPi (polarAngle b - Real.pi / 2)}

/-- Sorted list of unique boundary angles reduced modulo `π`. -/
noncomputable def buggyModPiBoundaryAngles {K : ℕ} (a : Fin K → Point2D) : List ℝ :=
  (Finset.univ.biUnion fun k ↦ modPiOrthAnglePair (a k)).sort (· ≤ ·)

/-- Candidate sector directions generated by the literal `(mod π)` variant of the planar
algorithm. -/
noncomputable def buggyModPiSectorDirections {K : ℕ} (a : Fin K → Point2D) : List Point2D :=
  let Θ := buggyModPiBoundaryAngles a
  (List.range (Θ.length / 2)).attach.map fun ⟨j, hj⟩ ↦
    have hj' : j + 1 < Θ.length := by
      have hlt : j < Θ.length / 2 := List.mem_range.mp hj
      omega
    dirVec2D (planarSectorMidpoint Θ j hj')

/-- Literal `(mod π)` variant of the planar algorithm obtained by reducing `arg(a_k) ± π / 2`
modulo `π` instead of modulo `2π`. -/
noncomputable def buggyModPiPlanarAlgorithm {K : ℕ} (a : Fin K → Point2D) : BinaryConfig K :=
  match buggyModPiSectorDirections a with
  | [] => fun _ ↦ 1
  | v₀ :: vs => vs.foldl (informedSamplingStep a) (inducedConfig a v₀)

private theorem cos_and_sin_polarAngle_pos {u : Point2D} (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    0 < Real.cos (polarAngle u) ∧ 0 < Real.sin (polarAngle u) := by
  have hnorm_pos : 0 < ‖toComplex2D u‖ := by
    rw [norm_toComplex2D, norm_pos_iff]
    intro hz
    rw [hz] at hu0
    simp at hu0
  have hcos : ‖toComplex2D u‖ * Real.cos (polarAngle u) = u 0 := by
    rw [polarAngle_def, Complex.norm_mul_cos_arg, toComplex2D_re]
  have hsin : ‖toComplex2D u‖ * Real.sin (polarAngle u) = u 1 := by
    rw [polarAngle_def, Complex.norm_mul_sin_arg, toComplex2D_im]
  exact ⟨pos_of_mul_pos_right (hcos.symm ▸ hu0) hnorm_pos.le,
    pos_of_mul_pos_right (hsin.symm ▸ hu1) hnorm_pos.le⟩

private theorem polarAngle_mem_Ioo_of_pos_pos {u : Point2D} (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    polarAngle u ∈ Set.Ioo 0 (Real.pi / 2) := by
  obtain ⟨hcos, hsin⟩ := cos_and_sin_polarAngle_pos hu0 hu1
  have hgt_neg_pi : -Real.pi < polarAngle u := Complex.neg_pi_lt_arg _
  have hle_pi : polarAngle u ≤ Real.pi := Complex.arg_le_pi _
  have hpos : 0 < polarAngle u := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt hlt hgt_neg_pi
      linarith
    · rw [heq, Real.sin_zero] at hsin
      linarith
  have hlt_pi2 : polarAngle u < Real.pi / 2 := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
    · have hlt_pi : polarAngle u < Real.pi := by
        refine lt_of_le_of_ne hle_pi fun hpi ↦ ?_
        rw [hpi, Real.sin_pi] at hsin
        linarith
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      linarith
    · rw [← heq, Real.cos_pi_div_two] at hcos
      linarith
  exact ⟨hpos, hlt_pi2⟩

private theorem polarAngle_mem_Ioo_of_pos_neg {u : Point2D} (hu0 : 0 < u 0) (hu1 : u 1 < 0) :
    polarAngle u ∈ Set.Ioo (-(Real.pi / 2)) 0 := by
  have hnorm_pos : 0 < ‖toComplex2D u‖ := by
    rw [norm_toComplex2D, norm_pos_iff]
    intro hz
    rw [hz] at hu0
    simp at hu0
  have hcos_mul : ‖toComplex2D u‖ * Real.cos (polarAngle u) = u 0 := by
    rw [polarAngle_def, Complex.norm_mul_cos_arg, toComplex2D_re]
  have hsin_mul : ‖toComplex2D u‖ * Real.sin (polarAngle u) = u 1 := by
    rw [polarAngle_def, Complex.norm_mul_sin_arg, toComplex2D_im]
  have hcos : 0 < Real.cos (polarAngle u) :=
    pos_of_mul_pos_right (hcos_mul.symm ▸ hu0) hnorm_pos.le
  have hsin : Real.sin (polarAngle u) < 0 := by
    by_contra hge
    have hmul : 0 ≤ ‖toComplex2D u‖ * Real.sin (polarAngle u) :=
      mul_nonneg hnorm_pos.le (not_lt.mp hge)
    linarith
  have hgt_neg_pi : -Real.pi < polarAngle u := Complex.neg_pi_lt_arg _
  have hle_pi : polarAngle u ≤ Real.pi := Complex.arg_le_pi _
  have hneg : polarAngle u < 0 := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
    · have hlt_pi : polarAngle u < Real.pi := by
        refine lt_of_le_of_ne hle_pi fun hpi ↦ ?_
        rw [hpi, Real.cos_pi] at hcos
        linarith
      have hpos := Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi
      linarith
    · rw [← heq, Real.sin_zero] at hsin
      linarith
  have hgt_neg_pi2 : -(Real.pi / 2) < polarAngle u := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hcos_eq : Real.cos (polarAngle u) = Real.cos (-polarAngle u) :=
        (Real.cos_neg (polarAngle u)).symm
      have hneg_cos : Real.cos (-polarAngle u) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      linarith
    · rw [heq, Real.cos_neg, Real.cos_pi_div_two] at hcos
      linarith
  exact ⟨hgt_neg_pi2, hneg⟩

private theorem modPiOrthAnglePair_eq_singleton_of_Ioo_zero_pi_div_two {b : Point2D}
    (hb : polarAngle b ∈ Set.Ioo 0 (Real.pi / 2)) :
    modPiOrthAnglePair b = {polarAngle b + Real.pi / 2} := by
  have hplus : modPi (polarAngle b + Real.pi / 2) = polarAngle b + Real.pi / 2 :=
    modPi_eq_of_mem_Ico ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩
  have hminus : modPi (polarAngle b - Real.pi / 2) = polarAngle b + Real.pi / 2 := by
    rw [← hplus, modPi_eq_modPi_iff]
    exact ⟨1, by push_cast; ring⟩
  simp [modPiOrthAnglePair, hplus, hminus]

private theorem modPiOrthAnglePair_eq_singleton_of_Ioo_neg_pi_div_two_zero {b : Point2D}
    (hb : polarAngle b ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    modPiOrthAnglePair b = {polarAngle b + Real.pi / 2} := by
  have hplus : modPi (polarAngle b + Real.pi / 2) = polarAngle b + Real.pi / 2 :=
    modPi_eq_of_mem_Ico ⟨by linarith [hb.1], by linarith [hb.2, Real.pi_pos]⟩
  have hminus : modPi (polarAngle b - Real.pi / 2) = polarAngle b + Real.pi / 2 := by
    rw [← hplus, modPi_eq_modPi_iff]
    exact ⟨1, by push_cast; ring⟩
  simp [modPiOrthAnglePair, hplus, hminus]

private theorem norm_zero_two : ‖(!₂[(0 : ℝ), 2] : Point2D)‖ = 2 := by
  have hsq : ‖(!₂[(0 : ℝ), 2] : Point2D)‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (!₂[(0 : ℝ), 2] : Point2D)]

private theorem norm_four_zero : ‖(!₂[(4 : ℝ), 0] : Point2D)‖ = 4 := by
  have hsq : ‖(!₂[(4 : ℝ), 0] : Point2D)‖ ^ 2 = 4 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (!₂[(4 : ℝ), 0] : Point2D)]

/-- Explicit `K = 2` counterexample showing that reducing `arg(a_k) ± π / 2` modulo `π` instead of
modulo `2π` yields a strictly suboptimal binary configuration (`2 < 4`). -/
theorem erratum1_modPi_suboptimal :
    let a : Fin 2 → Point2D := ![!₂[2, 1], !₂[2, -1]]
    (∀ k, a k ≠ 0) ∧
      ‖signedSum a (buggyModPiPlanarAlgorithm a)‖ = 2 ∧
      ‖signedSum a (fun _ ↦ 1)‖ = 4 ∧
      ‖signedSum a (fastExactPlanarAlgorithm a)‖ = 4 ∧
      ‖signedSum a (buggyModPiPlanarAlgorithm a)‖ <
        ‖signedSum a (fastExactPlanarAlgorithm a)‖ := by
  intro a
  have ha_ne : ∀ k, a k ≠ 0 := by
    intro k hk
    fin_cases k
    · have h0 := congrArg (fun v ↦ v 0) hk
      norm_num [a] at h0
    · have h0 := congrArg (fun v ↦ v 0) hk
      norm_num [a] at h0
  have hα0 : polarAngle (a 0) ∈ Set.Ioo 0 (Real.pi / 2) :=
    polarAngle_mem_Ioo_of_pos_pos (by norm_num [a]) (by norm_num [a])
  have hα1 : polarAngle (a 1) ∈ Set.Ioo (-(Real.pi / 2)) 0 :=
    polarAngle_mem_Ioo_of_pos_neg (by norm_num [a]) (by norm_num [a])
  have harg_conj : polarAngle (a 1) = -polarAngle (a 0) := by
    have hconj : toComplex2D (a 1) = (starRingEnd ℂ) (toComplex2D (a 0)) := by
      apply Complex.ext <;> simp [a, toComplex2D_def]
    have hne_pi : (toComplex2D (a 0)).arg ≠ Real.pi := by
      have hlt : (toComplex2D (a 0)).arg < Real.pi / 2 := hα0.2
      linarith [Real.pi_pos]
    rw [polarAngle_def, polarAngle_def, hconj, Complex.arg_conj]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi
  set α := polarAngle (a 0)
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  have hset :
      (Finset.univ.biUnion fun k ↦ modPiOrthAnglePair (a k)) =
        {Real.pi / 2 - α, α + Real.pi / 2} := by
    rw [huniv2, Finset.biUnion_insert, Finset.singleton_biUnion,
      modPiOrthAnglePair_eq_singleton_of_Ioo_zero_pi_div_two hα0,
      modPiOrthAnglePair_eq_singleton_of_Ioo_neg_pi_div_two_zero hα1, harg_conj]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · right; rfl
      · left; ring
    · rintro (rfl | rfl)
      · right; ring
      · left; rfl
  have hlt_angles : Real.pi / 2 - α < α + Real.pi / 2 := by linarith [hα0.1]
  have hsort : buggyModPiBoundaryAngles a = [Real.pi / 2 - α, α + Real.pi / 2] := by
    rw [buggyModPiBoundaryAngles, hset,
      Finset.sort_insert (· ≤ ·)
        (by simp only [Finset.mem_singleton, forall_eq]; exact hlt_angles.le)
        (by simp [hlt_angles.ne]),
      Finset.sort_singleton]
  have hdirs : buggyModPiSectorDirections a = [!₂[0, 1]] := by
    have hhalf : (buggyModPiBoundaryAngles a).length / 2 = 1 := by rw [hsort]; simp
    have hdir0 :
        dirVec2D (planarSectorMidpoint (buggyModPiBoundaryAngles a) 0 (by omega)) =
          !₂[0, 1] := by
      have hmid : planarSectorMidpoint (buggyModPiBoundaryAngles a) 0 (by omega) = Real.pi / 2 := by
        simp only [planarSectorMidpoint_def, hsort, List.getElem_cons_zero,
          List.getElem_cons_succ]
        ring
      rw [hmid, dirVec2D_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply List.ext_getElem
    · simp [buggyModPiSectorDirections, hhalf]
    · intro i hi1 hi2
      have hi0 : i = 0 := by
        simp [buggyModPiSectorDirections, hhalf] at hi1
        omega
      subst hi0
      simp [buggyModPiSectorDirections, hdir0]
  have hbuggy_sum : signedSum a (buggyModPiPlanarAlgorithm a) = !₂[0, 2] := by
    have halg : buggyModPiPlanarAlgorithm a = inducedConfig a !₂[0, 1] := by
      rw [buggyModPiPlanarAlgorithm, hdirs]
      rfl
    rw [halg, signedSum_def, Fin.sum_univ_two]
    have hc0 : inducedConfig a !₂[0, 1] 0 = 1 := by
      rw [inducedConfig_apply]
      apply realSgn_of_nonneg
      simp only [a, Matrix.cons_val_zero, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      norm_num
    have hc1 : inducedConfig a !₂[0, 1] 1 = -1 := by
      rw [inducedConfig_apply]
      apply realSgn_of_neg
      simp only [a, Matrix.cons_val_one, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
      norm_num
    rw [hc0, hc1]
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    simp [a]
    norm_num
  have hbuggy_norm : ‖signedSum a (buggyModPiPlanarAlgorithm a)‖ = 2 := by
    rw [hbuggy_sum, norm_zero_two]
  have hones_sum : signedSum a (fun _ ↦ 1) = !₂[4, 0] := by
    rw [signedSum_def, Fin.sum_univ_two]
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    simp [a]
    norm_num
  have hones_norm : ‖signedSum a (fun _ ↦ 1)‖ = 4 := by
    rw [hones_sum, norm_four_zero]
  have hfast_norm : ‖signedSum a (fastExactPlanarAlgorithm a)‖ = 4 := by
    apply le_antisymm
    · rcases Int.units_eq_one_or (fastExactPlanarAlgorithm a 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (fastExactPlanarAlgorithm a 1) with h1 | h1
      · have heq : fastExactPlanarAlgorithm a = fun _ ↦ 1 := by
          funext k; fin_cases k <;> simp [h0, h1]
        rw [heq, hones_norm]
      · have hsum : signedSum a (fastExactPlanarAlgorithm a) = !₂[0, 2] := by
          rw [signedSum_def, Fin.sum_univ_two, h0, h1]
          apply PiLp.ext; rw [Fin.forall_fin_two]; simp [a]; norm_num
        rw [hsum, norm_zero_two]; norm_num
      · have hsum : signedSum a (fastExactPlanarAlgorithm a) = !₂[0, -2] := by
          rw [signedSum_def, Fin.sum_univ_two, h0, h1]
          apply PiLp.ext; rw [Fin.forall_fin_two]; simp [a]; norm_num
        have hnorm_neg : ‖(!₂[(0 : ℝ), -2] : Point2D)‖ = 2 := by
          have hsq : ‖(!₂[(0 : ℝ), -2] : Point2D)‖ ^ 2 = 2 ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
          nlinarith [norm_nonneg (!₂[(0 : ℝ), -2] : Point2D)]
        rw [hsum, hnorm_neg]; norm_num
      · have hsum : signedSum a (fastExactPlanarAlgorithm a) = !₂[-4, 0] := by
          rw [signedSum_def, Fin.sum_univ_two, h0, h1]
          apply PiLp.ext; rw [Fin.forall_fin_two]; simp [a]; norm_num
        have hnorm_neg : ‖(!₂[(-4 : ℝ), 0] : Point2D)‖ = 4 := by
          have hsq : ‖(!₂[(-4 : ℝ), 0] : Point2D)‖ ^ 2 = 4 ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
          nlinarith [norm_nonneg (!₂[(-4 : ℝ), 0] : Point2D)]
        rw [hsum, hnorm_neg]
    · rw [← hones_norm]
      exact fastExactPlanarAlgorithm_isBinaryMax ha_ne (fun _ ↦ 1)
  exact ⟨ha_ne, hbuggy_norm, hones_norm, hfast_norm, by linarith⟩

end Papers.arxiv_2608_04133
