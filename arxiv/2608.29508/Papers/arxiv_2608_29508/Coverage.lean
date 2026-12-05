module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.FullDiagram
public import Papers.arxiv_2608_29508.FullSupport
public import Mathlib.Basic.Real.Basic

/-!
# Postcanonical Self-Duality and Full GHW Diagram Coverage

Formalization of Section 6.3 of `arXiv:2608.29508v1`: full-level prefix reflection and
postcanonical fold-back self-duality `C_X((N - λ_i) Q) = C_{n - i - 2}` along the injective zero
diagram, the full generalized Hamming weight (GHW) diagram `D_full` indexed by every integer
`0 ≤ h ≤ N`, its exact cell count `n (N + 1) / 2 = n (n + 2 g - 1) / 2`, the degree-forced
terminal coweight/weight tail for `2 g ≤ h ≤ N`, row-boundary exactness for `0 ≤ h < 2 g`, and the
unconditional full-diagram coverage theorem `Cov_full ≥ (n (n - 1) + 4 g) / (n (n + 2 g - 1)) >
1 / 2` whenever `2 g < n`.

## Main declarations

* `Papers.arxiv_2608_29508.full_prefix_zeroRowEntry`,
  `Papers.arxiv_2608_29508.full_prefix_reflection_upper`,
  `Papers.arxiv_2608_29508.postcanonical_upper_eq_nongapCode`,
  `Papers.arxiv_2608_29508.full_prefix_reflection_postcanonical`: full-prefix zero-row entries,
  upper-block reflection, and postcanonical fold-back onto row `i^∨ = n - i - 2`.
* `Papers.arxiv_2608_29508.ghwDiagramCells`,
  `Papers.arxiv_2608_29508.card_ghwDiagramCells_eq_sum_finrank`,
  `Papers.arxiv_2608_29508.two_mul_card_ghwDiagramCells`,
  `Papers.arxiv_2608_29508.card_ghwDiagramCells`: the full GHW diagram cell set and its total
  cardinality `n (N + 1) / 2 = n (n + 2 g - 1) / 2`.
* `Papers.arxiv_2608_29508.full_diagram_forced_tail`,
  `Papers.arxiv_2608_29508.full_diagram_low_degree_boundary`: forced terminal coweight/weight
  tail for `2 g ≤ h ≤ N` and top-dimension row-boundary exactness.
* `Papers.arxiv_2608_29508.ghwDiagramCoverage`,
  `Papers.arxiv_2608_29508.uniformExactGhwCells`,
  `Papers.arxiv_2608_29508.generalizedHammingWeight_of_mem_uniformExactGhwCells`,
  `Papers.arxiv_2608_29508.card_uniformExactGhwCells`,
  `Papers.arxiv_2608_29508.ghwDiagramCoverage_uniformExactGhwCells`,
  `Papers.arxiv_2608_29508.full_diagram_coverage`,
  `Papers.arxiv_2608_29508.full_diagram_coverage_uniformExactGhwCells`: GHW diagram coverage,
  uniformly determined exact cells, exact count `n (n - 1) / 2 + 2 g`, and the `> 1 / 2` coverage
  bound.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Section 6.3):
  `\label{thm:full-prefix-reflection}`,
  Remark 6.6 (`\eqref{eq:full-diagram-total-count}`),
  `\eqref{eq:full-diagram-forced-tail}`, `\eqref{eq:full-diagram-exact-count}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory

/-! ### Private combinatorics and coweight helpers -/

section Helpers

private lemma generalizedCoweight_ge_finrank_sub_aux {R κ : Type*} [Field R] [Finite κ]
    (C : LinearCode R κ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Module.finrank R C) :
    Module.finrank R C - s ≤ generalizedCoweight C s := by
  suffices ∀ t : ℕ, s + t ≤ Module.finrank R C → t ≤ generalizedCoweight C s by
    exact this (Module.finrank R C - s) (by omega)
  intro t ht
  induction t generalizing s with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hstep := generalizedCoweight_succ_add_one_le C (s := s) (by omega)
    have hprev := ih (s := s + 1) (by omega) (by omega)
    omega

private lemma generalizedCoweight_finrank_sub_of_range_subset {R κ : Type*} [Field R] [Finite κ]
    (C : LinearCode R κ) {L ρ : ℕ} (hrange : Finset.range L ⊆ coweightFinset C) (hρ : ρ < L) :
    ρ + 1 ≤ Module.finrank R C ∧ generalizedCoweight C (Module.finrank R C - ρ) = ρ := by
  let _ := Fintype.ofFinite κ
  have hL_le : L ≤ Module.finrank R C := by
    have hcard := Finset.card_le_card hrange
    rwa [Finset.card_range, card_coweightFinset] at hcard
  set s : ℕ := Module.finrank R C - ρ
  have hs1 : 1 ≤ s := by omega
  have hs_hi : s ≤ Module.finrank R C := Nat.sub_le _ _
  refine ⟨by omega, le_antisymm ?_ (by
    have h := generalizedCoweight_ge_finrank_sub_aux C hs1 hs_hi; omega)⟩
  by_contra hgt
  push Not at hgt
  have hsub : Finset.range (ρ + 1) ⊆
      (Finset.Icc (s + 1) (Module.finrank R C)).image (generalizedCoweight C) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm_cw : m ∈ coweightFinset C := hrange (Finset.mem_range.mpr (by omega))
    rcases mem_coweightFinset.mp hm_cw with ⟨t, ht1, htk, rfl⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, htk⟩, rfl⟩
    by_contra hts
    rcases eq_or_lt_of_le (by omega : t ≤ s) with rfl | hlt
    · omega
    · have hanti := generalizedCoweight_strictAntiOn C ht1 hlt hs_hi; omega
  have hcard := Finset.card_le_card hsub
  have hcard_img : ((Finset.Icc (s + 1) (Module.finrank R C)).image
      (generalizedCoweight C)).card ≤ ρ := Finset.card_image_le.trans (by simp [s]; omega)
  rw [Finset.card_range] at hcard
  omega

private lemma two_mul_sum_range_add_one (t : ℕ) :
    2 * ∑ m ∈ Finset.range t, (m + 1) = (t + 1) * t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end Helpers

/-! ### Postcanonical self-duality and full-prefix reflection -/

section PostcanonicalSelfDuality

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- **Full-prefix zero-row formula**: if `λ_i < |ι|` and for every `m ≤ r` the difference
`λ_i - λ_m` belongs to `Φ_X` and `γ_m(F / k) = λ_m`, then `M_{i, m + 1} = λ_i - λ_m` for every
`m ≤ r`. -/
theorem full_prefix_zeroRowEntry (hAJ : IsAJGorenstein k F Q P) {i r : ℕ}
    (hi : Q.weierstrassNongap i < Fintype.card ι)
    (hfull : ∀ m ≤ r, Q.weierstrassNongap m ≤ Q.weierstrassNongap i ∧
      Q.weierstrassNongap i - Q.weierstrassNongap m ∈ fullLevelSet hAJ.isFunctionField Q P ∧
      higherGonality k F m = Q.weierstrassNongap m)
    {m : ℕ} (hm : m ≤ r) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point i (m + 1) =
      Q.weierstrassNongap i - Q.weierstrassNongap m := by
  obtain ⟨hle, hmem, hgon⟩ := hfull m hm
  set j : ℕ := Q.weierstrassIndex (Q.weierstrassNongap i - Q.weierstrassNongap m)
  have hj_eq : Q.weierstrassNongap j = Q.weierstrassNongap i - Q.weierstrassNongap m :=
    Q.weierstrassNongap_weierstrassIndex (fullLevelSet_subset_weierstrassSemigroup hAJ hmem)
  rw [← hj_eq]
  exact full_level_product_eq hAJ (hj_eq.symm ▸ hmem) (by omega) hi hgon

/-- **Full-prefix reflection, part (i)** (upper-block form): if `λ_{i + 1} ≤ |ι|` and for every
`m ≤ r` one has `λ_m ≤ λ_i`, `λ_i - λ_m ∈ Φ_X`, and `γ_m(F / k) = λ_m`, then for
`C^+ = C_X((N - λ_i) Q)` and `δ = |ι| - λ_i`,
`M(C^+) ∩ [0, δ + λ_r - 2] = [0, δ + λ_r - 2] \ {δ + λ_m - 1 | 0 ≤ m < r}` and
`δ + λ_r - 1 ∉ M(C^+)`. -/
theorem full_prefix_reflection_upper (hAJ : IsAJGorenstein k F Q P) {i r : ℕ}
    (hi1 : Q.weierstrassNongap (i + 1) ≤ Fintype.card ι)
    (hfull : ∀ m ≤ r, Q.weierstrassNongap m ≤ Q.weierstrassNongap i ∧
      Q.weierstrassNongap i - Q.weierstrassNongap m ∈ fullLevelSet hAJ.isFunctionField Q P ∧
      higherGonality k F m = Q.weierstrassNongap m) :
    coweightFinset
        (onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i)) ∩
        Finset.range (Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1) =
      Finset.range (Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1) \
        (Finset.range r).image
          (fun m ↦ Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap m - 1) ∧
      Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1 ∉
        coweightFinset
          (onePointCode Q P hAJ.degree_eval hAJ.ne_point
            ((ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i)) := by
  have hi_lt1 : Q.weierstrassNongap i < Q.weierstrassNongap (i + 1) :=
    Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self i)
  have hi : Q.weierstrassNongap i < Fintype.card ι := hi_lt1.trans_le hi1
  have hri : r ≤ i :=
    (Q.weierstrassNongap_le_weierstrassNongap_iff hAJ.isFunctionField).mp (hfull r le_rfl).1
  have hup : ((ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i) ∈
      upperBlockSet k F Q (Fintype.card ι) i := mem_upperBlockSet_iff.mpr ⟨by omega, le_rfl⟩
  have hd_eq : ∀ m ≤ r,
      Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point i (m + 1) =
        Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap m := fun m hm ↦ by
    have hle := (hfull m hm).1
    rw [full_prefix_zeroRowEntry hAJ hi hfull hm]; omega
  have hinter := upper_prefix_coweightFinset_inter hAJ hi1 hup (Nat.le_add_left 1 r)
    (Nat.add_le_add_right hri 1)
  have hnot := upper_prefix_next_notMem_coweightFinset hAJ hi1 hup (Nat.le_add_left 1 r)
    (Nat.add_le_add_right hri 1)
  rw [hd_eq r le_rfl] at hinter hnot
  have himg : (Finset.Icc 1 (r + 1 - 1)).image
        (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point i ν - 1) =
      (Finset.range r).image
        (fun m ↦ Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap m - 1) := by
    ext x; simp only [Nat.add_sub_cancel, Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨ν, ⟨hν1, hνr⟩, rfl⟩
      have h1 := hd_eq (ν - 1) (by omega)
      rw [show (ν - 1) + 1 = ν by omega] at h1
      exact ⟨ν - 1, by omega, by rw [h1]⟩
    · rintro ⟨m, hmr, rfl⟩
      exact ⟨m + 1, ⟨by omega, by omega⟩, by rw [hd_eq m (by omega)]⟩
  rw [himg] at hinter; exact ⟨hinter, hnot⟩

/-- **Postcanonical fold-back identity**: on the postcanonical range `2 g ≤ λ_i < |ι|`, the dual
row index satisfies `|ι| - i - 2 = (|ι| - λ_i) + g - 2`, and the reflected upper-block code
`C_X((N - λ_i) Q)` coincides with the lower nongap code `C_{|ι| - i - 2}`. -/
theorem postcanonical_upper_eq_nongapCode (hAJ : IsAJGorenstein k F Q P) {i : ℕ}
    (h2g : 2 * genus k F ≤ Q.weierstrassNongap i)
    (hi : Q.weierstrassNongap i < Fintype.card ι) :
    Fintype.card ι - i - 2 = Fintype.card ι - Q.weierstrassNongap i + genus k F - 2 ∧
      onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i) =
        nongapCode Q P hAJ.degree_eval hAJ.ne_point (Fintype.card ι - i - 2) := by
  have hg1 := hAJ.one_le_genus
  have hgi : genus k F ≤ i :=
    (Q.two_mul_genus_le_weierstrassNongap_iff hAJ.isFunctionField hAJ.degree_point i).mp h2g
  have hlam_i : Q.weierstrassNongap i = genus k F + i :=
    Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point hgi
  refine ⟨by omega, ?_⟩
  have hN := hAJ.natCast_ajThreshold (Fintype.card ι)
  rcases eq_or_lt_of_le (by omega : 1 ≤ Fintype.card ι - Q.weierstrassNongap i) with hδ1 | hδ2
  · have hlam_gm1 : Q.weierstrassNongap (genus k F - 1) = 2 * genus k F - 2 :=
      Q.weierstrassNongap_genus_sub_one hAJ.isFunctionField hAJ.degree_point
        hAJ.isSymmetricNumerical hg1
    have hlam_g : Q.weierstrassNongap (genus k F) = genus k F + genus k F :=
      Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point le_rfl
    rw [show Fintype.card ι - i - 2 = genus k F - 1 by omega]
    exact onePointCode_eq_nongapCode Q P hAJ.degree_eval hAJ.ne_point
      (by rw [hlam_gm1, hN]; omega)
      (by rw [show genus k F - 1 + 1 = genus k F by omega, hlam_g, hN]; omega)
  · set j_dual : ℕ := Fintype.card ι - i - 2
    have hlam_dual : Q.weierstrassNongap j_dual = genus k F + j_dual :=
      Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point (by omega)
    rw [show (ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i =
      Q.weierstrassNongap j_dual by rw [hN, hlam_dual]; omega, nongapCode_def]

/-- **Full-prefix reflection, part (ii)** (postcanonical self-duality): if `2 g ≤ λ_i < |ι|` and
for every `m ≤ r` one has `λ_m ≤ λ_i`, `λ_i - λ_m ∈ Φ_X`, and `γ_m(F / k) = λ_m`, then
`i^∨ = |ι| - i - 2 = δ + g - 2` satisfies `C_X((N - λ_i) Q) = C_{i^∨}`, and
`M(C_{i^∨}) ∩ [0, δ + λ_r - 2] = [0, δ + λ_r - 2] \ {δ + λ_m - 1 | 0 ≤ m < r}` with
`δ + λ_r - 1 ∉ M(C_{i^∨})`. -/
theorem full_prefix_reflection_postcanonical (hAJ : IsAJGorenstein k F Q P) {i r : ℕ}
    (h2g : 2 * genus k F ≤ Q.weierstrassNongap i)
    (hi : Q.weierstrassNongap i < Fintype.card ι)
    (hfull : ∀ m ≤ r, Q.weierstrassNongap m ≤ Q.weierstrassNongap i ∧
      Q.weierstrassNongap i - Q.weierstrassNongap m ∈ fullLevelSet hAJ.isFunctionField Q P ∧
      higherGonality k F m = Q.weierstrassNongap m) :
    Fintype.card ι - i - 2 = Fintype.card ι - Q.weierstrassNongap i + genus k F - 2 ∧
      onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - Q.weierstrassNongap i) =
        nongapCode Q P hAJ.degree_eval hAJ.ne_point (Fintype.card ι - i - 2) ∧
      coweightFinset (nongapCode Q P hAJ.degree_eval hAJ.ne_point (Fintype.card ι - i - 2)) ∩
          Finset.range (Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1) =
        Finset.range (Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1) \
          (Finset.range r).image
            (fun m ↦ Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap m - 1) ∧
      Fintype.card ι - Q.weierstrassNongap i + Q.weierstrassNongap r - 1 ∉
        coweightFinset (nongapCode Q P hAJ.degree_eval hAJ.ne_point (Fintype.card ι - i - 2)) := by
  have hgi : genus k F ≤ i :=
    (Q.two_mul_genus_le_weierstrassNongap_iff hAJ.isFunctionField hAJ.degree_point i).mp h2g
  have hlam_i : Q.weierstrassNongap i = genus k F + i :=
    Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point hgi
  have hlam_i1 : Q.weierstrassNongap (i + 1) = genus k F + (i + 1) :=
    Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point (by omega)
  obtain ⟨hidx, hcode⟩ := postcanonical_upper_eq_nongapCode hAJ h2g hi
  obtain ⟨hinter, hnot⟩ := full_prefix_reflection_upper hAJ (by omega) hfull
  rw [hcode] at hinter hnot
  exact ⟨hidx, hcode, hinter, hnot⟩

end PostcanonicalSelfDuality

/-! ### The full GHW diagram, forced tails, and total cell count -/

section GHWDiagram

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- The **GHW diagram** cell set `{(h, r) ∈ ℕ × ℕ | 0 ≤ h ≤ N ∧ 1 ≤ r ≤ dim C_X(h Q)}`,
indexed by every integer `0 ≤ h ≤ N = ajThreshold k F |ι|`. -/
noncomputable def ghwDiagramCells (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 (ajThreshold k F (Fintype.card ι))).biUnion fun h ↦
    (Finset.Icc 1 (Module.finrank k (onePointCode Q P hP hPQ h))).map
      ⟨fun r ↦ (h, r), fun _ _ eq ↦ (Prod.mk.inj eq).2⟩

/-- Definitional formula for `ghwDiagramCells`. -/
theorem ghwDiagramCells_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) :
    ghwDiagramCells Q P hP hPQ =
      (Finset.Icc 0 (ajThreshold k F (Fintype.card ι))).biUnion fun h ↦
        (Finset.Icc 1 (Module.finrank k (onePointCode Q P hP hPQ h))).map
          ⟨fun r ↦ (h, r), fun _ _ eq ↦ (Prod.mk.inj eq).2⟩ :=
  rfl

/-- Membership characterization for `ghwDiagramCells`. -/
@[simp, grind =]
theorem mem_ghwDiagramCells_iff {Q : Place k F} {P : ι → Place k F}
    {hP : ∀ i, (P i).degree = 1} {hPQ : ∀ i, P i ≠ Q} {p : ℕ × ℕ} :
    p ∈ ghwDiagramCells Q P hP hPQ ↔
      p.1 ≤ ajThreshold k F (Fintype.card ι) ∧
        1 ≤ p.2 ∧ p.2 ≤ Module.finrank k (onePointCode Q P hP hPQ p.1) := by
  rw [ghwDiagramCells_def, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_map]
  exact ⟨fun ⟨_, hh, _, ⟨hr1, hrk⟩, eq⟩ ↦ eq ▸ ⟨hh, hr1, hrk⟩,
    fun ⟨hh, hr1, hrk⟩ ↦ ⟨p.1, hh, p.2, ⟨hr1, hrk⟩, Prod.eta p⟩⟩

/-- Row-sum formula for the cardinality of `ghwDiagramCells`:
`|D_full| = ∑_{0 ≤ h ≤ N} dim C_X(h Q)`. -/
theorem card_ghwDiagramCells_eq_sum_finrank (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) :
    (ghwDiagramCells Q P hP hPQ).card =
      ∑ h ∈ Finset.Icc 0 (ajThreshold k F (Fintype.card ι)),
        Module.finrank k (onePointCode Q P hP hPQ h) := by
  rw [ghwDiagramCells_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.card_map, Nat.card_Icc]; omega
  · intro h₁ _ h₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, heq₁⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq₂⟩
    exact hne (congrArg Prod.fst (heq₁.trans heq₂.symm))

section AJGorensteinDiagram

variable {Q : Place k F} {P : ι → Place k F}

/-- Division-free complementary-dimension identity `2 * |D_full| = |ι| * (N + 1)`. -/
theorem two_mul_card_ghwDiagramCells (hAJ : IsAJGorenstein k F Q P) :
    2 * (ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card =
      Fintype.card ι * (ajThreshold k F (Fintype.card ι) + 1) := by
  set N : ℕ := ajThreshold k F (Fintype.card ι)
  have hIcc : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext h; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
  rw [card_ghwDiagramCells_eq_sum_finrank, hIcc, two_mul]
  have hrefl :
      (∑ h ∈ Finset.range (N + 1),
          Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)) =
        ∑ h ∈ Finset.range (N + 1),
          Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point ((N - h : ℕ) : ℤ)) :=
    (Finset.sum_range_reflect
      (fun m : ℕ ↦ Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point m))
      (N + 1)).symm.trans (Finset.sum_congr rfl fun h _ ↦ by rw [Nat.add_sub_cancel])
  nth_rw 2 [hrefl]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ h ∈ Finset.range (N + 1),
      Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) +
        Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point ((N - h : ℕ) : ℤ)) =
      Fintype.card ι := fun h hh ↦ by
    rw [Finset.mem_range] at hh
    rw [show ((N - h : ℕ) : ℤ) = (N : ℤ) - (h : ℤ) by omega]
    exact finrank_onePointCode_add_compl hAJ h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- **Total cell count of the GHW diagram**:
`|D_full| = |ι| * (N + 1) / 2 = |ι| * (|ι| + 2 g - 1) / 2`. -/
theorem card_ghwDiagramCells (hAJ : IsAJGorenstein k F Q P) :
    (ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card =
        Fintype.card ι * (ajThreshold k F (Fintype.card ι) + 1) / 2 ∧
      (ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card =
        Fintype.card ι * (Fintype.card ι + 2 * genus k F - 1) / 2 := by
  have hg := hAJ.one_le_genus
  have h2 := two_mul_card_ghwDiagramCells hAJ
  have hN1 : ajThreshold k F (Fintype.card ι) + 1 = Fintype.card ι + 2 * genus k F - 1 := by
    rw [ajThreshold_def]; omega
  refine ⟨by omega, ?_⟩
  rw [← hN1]; omega

/-- **Forced terminal tail along the GHW diagram**: for `2 g ≤ h ≤ N` and `0 ≤ ρ ≤ h - 2 g`,
`ρ + 1 ≤ dim C_X(h Q)`, `M_{dim C_X(h Q) - ρ}(C_X(h Q)) = ρ`,
and `d_{dim C_X(h Q) - ρ}(C_X(h Q)) = |ι| - ρ`. -/
theorem full_diagram_forced_tail (hAJ : IsAJGorenstein k F Q P) {h ρ : ℕ}
    (hh_lo : 2 * genus k F ≤ h) (hh_hi : h ≤ ajThreshold k F (Fintype.card ι))
    (hρ : ρ ≤ h - 2 * genus k F) :
    ρ + 1 ≤ Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) ∧
      generalizedCoweight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
          (Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) - ρ) =
        ρ ∧
      generalizedHammingWeight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
          (Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) - ρ) =
        Fintype.card ι - ρ := by
  have hg := hAJ.one_le_genus
  set N : ℕ := ajThreshold k F (Fintype.card ι)
  have hN_def : N = Fintype.card ι + 2 * genus k F - 2 := rfl
  set t : ℕ := N - h
  have ht_lt : t < Fintype.card ι := by omega
  have ht1_le : t + 1 ≤ Fintype.card ι := by omega
  have hprof0 : divisorZeroProfile P (onePointDivisor Q t) (t + 1) = 0 := by
    by_contra hne
    obtain ⟨U, hUcard, hUdim⟩ :=
      (le_divisorZeroProfile_iff P (onePointDivisor Q t) (r := 1) ht1_le).mp (by omega)
    have hneg : Divisor.degree (onePointDivisor Q t - evalSubdivisor P U) < 0 := by
      rw [Divisor.degree_sub, degree_onePointDivisor hAJ.degree_point,
        degree_evalSubdivisor hAJ.degree_eval U, hUcard]; omega
    rw [Divisor.dim_eq_zero_of_degree_neg hAJ.isFunctionField hneg] at hUdim; omega
  set C_t := onePointCode Q P hAJ.degree_eval hAJ.ne_point t
  have hcw_le : ∀ m ∈ coweightFinset C_t, m ≤ t := by
    have hthr := divisorZeroProfile_onePointDivisor_eq_coweightThreshold hAJ
      (by exact_mod_cast ht_lt : (t : ℤ) < Fintype.card ι) (t + 1)
    rw [hprof0, coweightThreshold_eq_card_filter C_t ht1_le] at hthr
    have hemp : (coweightFinset C_t).filter (t + 1 ≤ ·) = ∅ := Finset.card_eq_zero.mp hthr.symm
    intro m hm; by_contra hgt
    exact Finset.notMem_empty m (hemp ▸ Finset.mem_filter.mpr ⟨hm, by omega⟩)
  set C_h := onePointCode Q P hAJ.degree_eval hAJ.ne_point h
  have hcompl_eq : (ajThreshold k F (Fintype.card ι) : ℤ) - (h : ℤ) = (t : ℤ) := by
    change (N : ℤ) - (h : ℤ) = (t : ℤ); omega
  have hrange : Finset.range (h - 2 * genus k F + 1) ⊆ coweightFinset C_h := fun x hx ↦ by
    rw [Finset.mem_range] at hx
    rw [coweightFinset_onePointCode_compl hAJ h, hcompl_eq, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_image]
    exact ⟨by omega, fun ⟨m, hm, hm_eq⟩ ↦ by have := hcw_le m hm; omega⟩
  obtain ⟨hdim, hcw⟩ := generalizedCoweight_finrank_sub_of_range_subset C_h hrange
    (by omega : ρ < h - 2 * genus k F + 1)
  have hsum := generalizedHammingWeight_add_generalizedCoweight C_h
    (s := Module.finrank k C_h - ρ) (Nat.sub_le _ _)
  exact ⟨hdim, hcw, by omega⟩

end AJGorensteinDiagram

/-- **Row-boundary exactness at top dimension**: whenever `0 < |ι|` and `h : ℕ`, the code
`C_X(h Q)` contains the nonzero all-ones word, so `1 ≤ dim C_X(h Q)`,
`M_{dim C_X(h Q)}(C_X(h Q)) = 0`, and `d_{dim C_X(h Q)}(C_X(h Q)) = |ι|`. -/
theorem full_diagram_low_degree_boundary (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (hn : 0 < Fintype.card ι) (h : ℕ) :
    1 ≤ Module.finrank k (onePointCode Q P hP hPQ h) ∧
      generalizedCoweight (onePointCode Q P hP hPQ h)
          (Module.finrank k (onePointCode Q P hP hPQ h)) =
        0 ∧
      generalizedHammingWeight (onePointCode Q P hP hPQ h)
          (Module.finrank k (onePointCode Q P hP hPQ h)) =
        Fintype.card ι := by
  set C_h := onePointCode Q P hP hPQ h
  have h1_mem : (fun _ : ι ↦ (1 : k)) ∈ C_h :=
    one_mem_onePointCode Q P hP hPQ (Nat.cast_nonneg h)
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp hn
  have h1_ne : (⟨fun _ : ι ↦ (1 : k), h1_mem⟩ : C_h) ≠ 0 := fun heq ↦
    one_ne_zero (congrFun (congrArg Subtype.val heq) hne_ι.some)
  have hdim_pos : 0 < Module.finrank k C_h :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, h1_ne⟩
  have hcw := generalizedCoweight_finrank_eq_zero_of_one_mem h1_mem
  have hsum := generalizedHammingWeight_add_generalizedCoweight C_h (s := Module.finrank k C_h)
    le_rfl
  exact ⟨hdim_pos, hcw, by omega⟩

/-! ### Full-diagram coverage and exact-cell lower bound -/

/-- The **coverage** `Cov_full(E) = |E| / |D_full|` of a set `E` of GHW-diagram cells. -/
noncomputable def ghwDiagramCoverage (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (E : Finset (ℕ × ℕ)) : ℝ :=
  (E.card : ℝ) / ((ghwDiagramCells Q P hP hPQ).card : ℝ)

/-- Definitional formula for `ghwDiagramCoverage`. -/
theorem ghwDiagramCoverage_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) (E : Finset (ℕ × ℕ)) :
    ghwDiagramCoverage Q P hP hPQ E =
      (E.card : ℝ) / ((ghwDiagramCells Q P hP hPQ).card : ℝ) :=
  rfl

/-- The subset of `ghwDiagramCells` whose entries are uniformly determined across all
AJ-Gorenstein triples by the top-dimension boundary (`0 ≤ h < 2 g`, `r = dim C_X(h Q)`) and the
degree-forced terminal tail (`2 g ≤ h ≤ N`, `dim C_X(h Q) - (h - 2 g) ≤ r ≤ dim C_X(h Q)`). -/
noncomputable def uniformExactGhwCells (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) : Finset (ℕ × ℕ) :=
  (ghwDiagramCells Q P hP hPQ).filter fun p ↦
    (p.1 < 2 * genus k F ∧ p.2 = Module.finrank k (onePointCode Q P hP hPQ p.1)) ∨
      (2 * genus k F ≤ p.1 ∧
        Module.finrank k (onePointCode Q P hP hPQ p.1) - (p.1 - 2 * genus k F) ≤ p.2)

/-- Definitional formula for `uniformExactGhwCells`. -/
theorem uniformExactGhwCells_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) :
    uniformExactGhwCells Q P hP hPQ =
      (ghwDiagramCells Q P hP hPQ).filter fun p ↦
        (p.1 < 2 * genus k F ∧ p.2 = Module.finrank k (onePointCode Q P hP hPQ p.1)) ∨
          (2 * genus k F ≤ p.1 ∧
            Module.finrank k (onePointCode Q P hP hPQ p.1) - (p.1 - 2 * genus k F) ≤ p.2) :=
  rfl

/-- Membership characterization for `uniformExactGhwCells`. -/
@[simp, grind =]
theorem mem_uniformExactGhwCells_iff {Q : Place k F} {P : ι → Place k F}
    {hP : ∀ i, (P i).degree = 1} {hPQ : ∀ i, P i ≠ Q} {p : ℕ × ℕ} :
    p ∈ uniformExactGhwCells Q P hP hPQ ↔
      p ∈ ghwDiagramCells Q P hP hPQ ∧
        ((p.1 < 2 * genus k F ∧ p.2 = Module.finrank k (onePointCode Q P hP hPQ p.1)) ∨
          (2 * genus k F ≤ p.1 ∧
            Module.finrank k (onePointCode Q P hP hPQ p.1) - (p.1 - 2 * genus k F) ≤ p.2)) := by
  rw [uniformExactGhwCells_def, Finset.mem_filter]

/-- `uniformExactGhwCells` is a subset of `ghwDiagramCells`. -/
theorem uniformExactGhwCells_subset (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) :
    uniformExactGhwCells Q P hP hPQ ⊆ ghwDiagramCells Q P hP hPQ :=
  Finset.filter_subset _ _

section AJGorensteinCoverage

variable {Q : Place k F} {P : ι → Place k F}

/-- Every cell `(h, r) ∈ uniformExactGhwCells` has its generalized coweight equal to
`dim C_X(h Q) - r` and its generalized Hamming weight equal to `|ι| - (dim C_X(h Q) - r)`. -/
theorem generalizedHammingWeight_of_mem_uniformExactGhwCells (hAJ : IsAJGorenstein k F Q P)
    {p : ℕ × ℕ} (hp : p ∈ uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point) :
    generalizedCoweight (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1) p.2 =
        Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1) - p.2 ∧
      generalizedHammingWeight (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1) p.2 =
        Fintype.card ι -
          (Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1) - p.2) := by
  rw [mem_uniformExactGhwCells_iff, mem_ghwDiagramCells_iff] at hp
  obtain ⟨⟨hh_hi, hr1, hrk⟩, ⟨_, hreq⟩ | ⟨hh_lo, htail⟩⟩ := hp
  · set C_p := onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1
    have hk_card : Module.finrank k C_p ≤ Fintype.card ι := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C_p
    obtain ⟨_, hcw, hghw⟩ := full_diagram_low_degree_boundary Q P hAJ.degree_eval hAJ.ne_point
      (by omega) p.1
    rw [hreq, Nat.sub_self, Nat.sub_zero]
    exact ⟨hcw, hghw⟩
  · set C_p := onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1
    set ρ : ℕ := Module.finrank k C_p - p.2
    obtain ⟨_, hcw, hghw⟩ := full_diagram_forced_tail hAJ hh_lo hh_hi
      (by omega : ρ ≤ p.1 - 2 * genus k F)
    rw [show Module.finrank k C_p - ρ = p.2 by omega] at hcw hghw
    exact ⟨hcw, hghw⟩

/-- Division-free exact-cell count `2 * |uniformExactGhwCells| = |ι| * (|ι| - 1) + 4 g` when
`2 g < |ι|`. -/
theorem two_mul_card_uniformExactGhwCells (hAJ : IsAJGorenstein k F Q P)
    (hn : 2 * genus k F < Fintype.card ι) :
    2 * (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point).card =
      Fintype.card ι * (Fintype.card ι - 1) + 4 * genus k F := by
  have hg := hAJ.one_le_genus
  set n : ℕ := Fintype.card ι
  set g : ℕ := genus k F
  set N : ℕ := ajThreshold k F n
  have hN_def : N = n + 2 * g - 2 := rfl
  let emb (h : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun r ↦ (h, r), fun _ _ eq ↦ (Prod.mk.inj eq).2⟩
  have emb_apply (h r : ℕ) : emb h r = (h, r) := rfl
  let P_pred : ℕ × ℕ → Prop := fun p ↦
    (p.1 < 2 * g ∧ p.2 = Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1)) ∨
      (2 * g ≤ p.1 ∧
        Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point p.1) - (p.1 - 2 * g) ≤ p.2)
  let row (h : ℕ) : Finset (ℕ × ℕ) :=
    (((Finset.Icc 1
      (Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h))).map (emb h)).filter
      P_pred)
  have hdisj : ((Finset.Icc 0 N : Set ℕ)).PairwiseDisjoint row := by
    intro h₁ _ h₂ _ hne; dsimp only [Function.onFun, row]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hp₁).1 with ⟨_, _, heq₁⟩
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hp₂).1 with ⟨_, _, heq₂⟩
    exact hne (congrArg Prod.fst (heq₁.trans heq₂.symm))
  have hcard_sum : (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point).card =
      ∑ h ∈ Finset.Icc 0 N, (row h).card := by
    rw [uniformExactGhwCells_def, ghwDiagramCells_def, Finset.filter_biUnion]
    exact Finset.card_biUnion hdisj
  have hsplit_Icc : Finset.Icc 0 N = Finset.Ico 0 (2 * g) ∪ Finset.Icc (2 * g) N := by
    ext h; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_Icc : Disjoint (Finset.Ico 0 (2 * g)) (Finset.Icc (2 * g) N) :=
    Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ by
      rw [Finset.mem_Ico] at hh₁; rw [Finset.mem_Icc] at hh₂; omega
  have hlow_card : ∀ h ∈ Finset.Ico 0 (2 * g), (row h).card = 1 := fun h hh ↦ by
    rw [Finset.mem_Ico] at hh
    set kh := Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
    have hkh1 : 1 ≤ kh :=
      (full_diagram_low_degree_boundary Q P hAJ.degree_eval hAJ.ne_point (by omega) h).1
    have hset : row h = {(h, kh)} := by
      ext p; simp only [row, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc, emb_apply, P_pred,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨r, _, rfl⟩, ⟨_, hreq⟩ | ⟨_, _⟩⟩
        · exact Prod.ext rfl hreq
        · omega
      · rintro rfl; exact ⟨⟨kh, ⟨hkh1, le_rfl⟩, rfl⟩, Or.inl ⟨hh.2, rfl⟩⟩
    rw [hset, Finset.card_singleton]
  have hhigh_card : ∀ h ∈ Finset.Icc (2 * g) N, (row h).card = h - 2 * g + 1 := fun h hh ↦ by
    rw [Finset.mem_Icc] at hh
    set kh := Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
    have hkh_ge : (h - 2 * g) + 1 ≤ kh := (full_diagram_forced_tail hAJ hh.1 hh.2 le_rfl).1
    have hset : row h = (Finset.Icc (kh - (h - 2 * g)) kh).map (emb h) := by
      ext p; simp only [row, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc, emb_apply, P_pred]
      constructor
      · rintro ⟨⟨r, ⟨_, hrk⟩, rfl⟩, ⟨_, _⟩ | ⟨_, hge⟩⟩
        · omega
        · exact ⟨r, ⟨hge, hrk⟩, rfl⟩
      · rintro ⟨r, ⟨hr_lo, hrk⟩, rfl⟩; exact ⟨⟨r, ⟨by omega, hrk⟩, rfl⟩, Or.inr ⟨hh.1, hr_lo⟩⟩
    rw [hset, Finset.card_map, Nat.card_Icc]; omega
  rw [hcard_sum, hsplit_Icc, Finset.sum_union hdisj_Icc, Finset.sum_congr rfl hlow_card,
    Finset.sum_congr rfl hhigh_card, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hreindex : ∑ h ∈ Finset.Icc (2 * g) N, (h - 2 * g + 1) =
      ∑ m ∈ Finset.range (n - 1), (m + 1) :=
    Finset.sum_nbij' (fun h ↦ h - 2 * g) (fun m ↦ 2 * g + m)
      (fun h hh ↦ by rw [Finset.mem_Icc] at hh; rw [Finset.mem_range]; omega)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun h hh ↦ by rw [Finset.mem_Icc] at hh; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hreindex, mul_add, two_mul_sum_range_add_one, show n - 1 + 1 = n by omega]
  omega

/-- **Exact-cell count in the GHW diagram**: for `2 g < |ι|`,
`|uniformExactGhwCells| = |ι| * (|ι| - 1) / 2 + 2 g`. -/
theorem card_uniformExactGhwCells (hAJ : IsAJGorenstein k F Q P)
    (hn : 2 * genus k F < Fintype.card ι) :
    (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point).card =
      Fintype.card ι * (Fintype.card ι - 1) / 2 + 2 * genus k F := by
  have h2 := two_mul_card_uniformExactGhwCells hAJ hn
  have hsum := two_mul_sum_range_add_one (Fintype.card ι - 1)
  rw [show Fintype.card ι - 1 + 1 = Fintype.card ι by omega] at hsum
  omega

/-- Exact coverage formula on `uniformExactGhwCells`: for `2 g < |ι|`,
`Cov_full(uniformExactGhwCells) = (|ι| * (|ι| - 1) + 4 g) / (|ι| * (|ι| + 2 g - 1))`. -/
theorem ghwDiagramCoverage_uniformExactGhwCells (hAJ : IsAJGorenstein k F Q P)
    (hn : 2 * genus k F < Fintype.card ι) :
    ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point
        (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point) =
      ((Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1)) := by
  have hg := hAJ.one_le_genus
  have h2E := two_mul_card_uniformExactGhwCells hAJ hn
  have h2D := two_mul_card_ghwDiagramCells hAJ
  have hN1 : ajThreshold k F (Fintype.card ι) + 1 = Fintype.card ι + 2 * genus k F - 1 := by
    rw [ajThreshold_def]; omega
  rw [hN1] at h2D
  have h2E_real : 2 * ((uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point).card : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F := by
    have hcast : ((2 * (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point).card : ℕ) : ℝ) =
        ((Fintype.card ι * (Fintype.card ι - 1) + 4 * genus k F : ℕ) : ℝ) :=
      congrArg Nat.cast h2E
    have hn1 : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    push_cast [hn1] at hcast; exact hcast
  have h2D_real : 2 * ((ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1) := by
    have hcast : ((2 * (ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card : ℕ) : ℝ) =
        ((Fintype.card ι * (Fintype.card ι + 2 * genus k F - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast h2D
    have hd1 : ((Fintype.card ι + 2 * genus k F - 1 : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) + 2 * (genus k F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι + 2 * genus k F)]; push_cast; ring
    push_cast [hd1] at hcast; exact hcast
  rw [ghwDiagramCoverage_def, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    h2E_real, h2D_real]

/-- **Full-diagram coverage theorem**: in an AJ-Gorenstein triple with `2 g < |ι|`,
for every exact-cell set `E` with `uniformExactGhwCells ⊆ E ⊆ ghwDiagramCells`, the full-diagram
coverage satisfies `(|ι| * (|ι| - 1) + 4 g) / (|ι| * (|ι| + 2 g - 1)) ≤ Cov_full(E) ≤ 1` and
`1 / 2 < (|ι| * (|ι| - 1) + 4 g) / (|ι| * (|ι| + 2 g - 1))`, hence `1 / 2 < Cov_full(E)`. -/
theorem full_diagram_coverage (hAJ : IsAJGorenstein k F Q P)
    (hn : 2 * genus k F < Fintype.card ι) {E : Finset (ℕ × ℕ)}
    (hE_lo : uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point ⊆ E)
    (hE_hi : E ⊆ ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point) :
    ((Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1)) ≤
        ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point E ∧
      ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point E ≤ 1 ∧
      1 / 2 < ((Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1)) ∧
      1 / 2 < ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point E := by
  have hg := hAJ.one_le_genus
  have h2D := two_mul_card_ghwDiagramCells hAJ
  rw [show ajThreshold k F (Fintype.card ι) + 1 = Fintype.card ι + 2 * genus k F - 1 by
    rw [ajThreshold_def]; omega] at h2D
  have hD_pos : (0 : ℝ) < ((ghwDiagramCells Q P hAJ.degree_eval hAJ.ne_point).card : ℝ) := by
    refine Nat.cast_pos.mpr ?_
    have hprod_pos : 0 < Fintype.card ι * (Fintype.card ι + 2 * genus k F - 1) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hcov_lo : ((Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1)) ≤
      ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point E := by
    rw [← ghwDiagramCoverage_uniformExactGhwCells hAJ hn, ghwDiagramCoverage_def,
      ghwDiagramCoverage_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hE_lo)) hD_pos.le
  have hcov_hi : ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point E ≤ 1 := by
    rw [ghwDiagramCoverage_def, div_le_one hD_pos]
    exact Nat.cast_le.mpr (Finset.card_le_card hE_hi)
  set r_gap : ℕ := Fintype.card ι - 2 * genus k F
  have hr_pos : (1 : ℝ) ≤ (r_gap : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_gap)
  have hg_pos : (1 : ℝ) ≤ (genus k F : ℝ) := by exact_mod_cast hg
  have hn_eq : (Fintype.card ι : ℝ) = 2 * (genus k F : ℝ) + (r_gap : ℝ) := by
    exact_mod_cast (by omega : Fintype.card ι = 2 * genus k F + r_gap)
  set num : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι - 1) + 4 * genus k F
  set den : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι + 2 * genus k F - 1)
  have hden_pos : 0 < den := by dsimp only [den]; rw [hn_eq]; nlinarith
  have hdiff_pos : 0 < 2 * num - den := by
    have hid : 2 * num - den =
        (r_gap : ℝ) * (2 * (genus k F : ℝ) + (r_gap : ℝ) - 1) + 6 * (genus k F : ℝ) := by
      dsimp only [num, den]; rw [hn_eq]; ring
    rw [hid]; nlinarith
  have hgt_half : (1 : ℝ) / 2 < num / den := by
    rw [div_lt_div_iff₀ (by positivity) hden_pos]; linarith
  exact ⟨hcov_lo, hcov_hi, hgt_half, hgt_half.trans_le hcov_lo⟩

/-- Specialization of `full_diagram_coverage` to `E = uniformExactGhwCells`. -/
theorem full_diagram_coverage_uniformExactGhwCells (hAJ : IsAJGorenstein k F Q P)
    (hn : 2 * genus k F < Fintype.card ι) :
    1 / 2 < ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point
        (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point) ∧
      ghwDiagramCoverage Q P hAJ.degree_eval hAJ.ne_point
        (uniformExactGhwCells Q P hAJ.degree_eval hAJ.ne_point) ≤ 1 := by
  have h := full_diagram_coverage hAJ hn (Finset.Subset.refl _)
    (uniformExactGhwCells_subset Q P hAJ.degree_eval hAJ.ne_point)
  exact ⟨h.2.2.2, h.2.1⟩

end AJGorensteinCoverage

end GHWDiagram

end Papers.arxiv_2608_29508
