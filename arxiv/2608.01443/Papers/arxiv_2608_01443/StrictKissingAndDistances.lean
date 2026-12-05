module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Nine-distance theorem and
   growth of best-approximation denominators", arXiv:2608.01443,
   https://arxiv.org/abs/2608.01443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01443.Defs
public import PaperLib.Geometry.SpherePacking.KissingNumber
public import PaperLib.Geometry.SpherePacking.DensestLattice

/-!
# Strict Kissing Number Growth and Nearest-Neighbour Distance Counting

Formalization of Sections 1, 4, 5, and 6 of Nikita Shulga,
*Nine-distance theorem and growth of best-approximation denominators* (`arXiv:2608.01443`),
covering the strict kissing number $\sigma_d^>$, the denominator-growth bound via $\sigma_d^>$,
the exact formula for nearest-neighbour distances $\delta_{i,N}$ and $g_N(\alpha, \mathcal{L})$,
the general interval-counting reduction, the finite-order reduction, and the kissing-number
distance bound $g_N(\alpha, \mathcal{L}) \le \sigma_d^> + 1 \le \sigma_d + 1$.

## Main declarations

- `IsStrictSphericalCode`, `strictKissingNumber`, `strictKissingNumber_le_kissingNumber`,
  `two_le_strictKissingNumber`, `card_le_strictKissingNumber_of_inner_lt_half` (§1, §4)
- `bestDen_strictKissing_growth` (`thm:strict-growth`, §4)
- `distinctCosets`, `nearestNeighborDist_eq_min`, `bestDenIdxInInterval`,
  `bestDenStrictIdxInInterval`, `numNearestNeighborDists_eq_one_add_ncard`,
  `numNearestNeighborDists_le_one_add_ncard` (`prop:distance-formula`, §5)
- `card_bestDenIdxInInterval_le_of_step`, `numNearestNeighborDists_eq_one_of_not_distinctCosets`,
  `numNearestNeighborDists_le_strictKissingNumber_add_one`,
  `numNearestNeighborDists_le_kissingNumber_add_one` (§5, `eq:kissing-distance-bound` in §6)

## Source correspondence

- `9distancesShulga.tex`:
  - Section 1 (L577–583): `IsStrictSphericalCode`, `strictKissingNumber`,
    `strictKissingNumber_le_kissingNumber`.
  - Section 4 (`thm:strict-growth`, L989–1057): `bestDen_strictKissing_growth`.
  - Section 5 (`prop:distance-formula`, `eq:delta-formula`, `eq:g-formula`, `eq:g-formula-upper`,
    L1072–1136): `distinctCosets`, `nearestNeighborDist_eq_min`, `bestDenIdxInInterval`,
    `bestDenStrictIdxInInterval`, `numNearestNeighborDists_eq_one_add_ncard`,
    `numNearestNeighborDists_le_one_add_ncard`, `card_bestDenIdxInInterval_le_of_step`,
    `numNearestNeighborDists_eq_one_of_not_distinctCosets`.
  - Section 6 (`eq:kissing-distance-bound`, L1166–1171):
    `numNearestNeighborDists_le_strictKissingNumber_add_one`,
    `numNearestNeighborDists_le_kissingNumber_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01443

open Metric Module Set Submodule
open scoped InnerProductSpace

section StrictKissingNumber

/-- A unit spherical code `C` in `EuclideanSpace ℝ (Fin d)` has strict `60°` separation if every
`x ∈ C` has norm `1` and distinct points in `C` have inner product strictly less than `1 / 2`. -/
def IsStrictSphericalCode (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫_ℝ < 1 / 2

/-- Definitional unfolding of `IsStrictSphericalCode`. -/
theorem isStrictSphericalCode_def (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    IsStrictSphericalCode d C =
      ((∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫_ℝ < 1 / 2) := by rfl

/-- Characterization of `IsStrictSphericalCode`. -/
@[simp]
theorem isStrictSphericalCode_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} :
    IsStrictSphericalCode d C ↔
      (∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫_ℝ < 1 / 2 := by exact Iff.rfl

/-- Every strict spherical code is a unit spherical code with inner-product bound `1 / 2`. -/
theorem IsStrictSphericalCode.isSphericalCode {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsStrictSphericalCode d C) : EuclideanGeometry.IsSphericalCode d (1 / 2) C :=
  ⟨hC.1, fun _ hx _ hy hne ↦ (hC.2 hx hy hne).le⟩

/-- Every strict spherical code in `ℝ^d` is finite. -/
theorem IsStrictSphericalCode.finite {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsStrictSphericalCode d C) : C.Finite :=
  hC.isSphericalCode.finite (by norm_num)

/-- The strict kissing number $\sigma_d^>$: the maximum cardinality of a finite set of unit
vectors in `ℝ^d` with pairwise inner products strictly less than `1 / 2`. -/
noncomputable def strictKissingNumber (d : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
    C.Finite ∧ C.ncard = n ∧ IsStrictSphericalCode d C }

/-- Definitional unfolding of `strictKissingNumber`. -/
theorem strictKissingNumber_def (d : ℕ) :
    strictKissingNumber d = sSup { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsStrictSphericalCode d C } := by rfl

private theorem bddAbove_strictKissingCardSet (d : ℕ) :
    BddAbove { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsStrictSphericalCode d C } := by
  refine ⟨EuclideanGeometry.kissingNumber d, fun n hn ↦ ?_⟩
  rcases hn with ⟨C, _, rfl, hC⟩
  rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half]
  exact hC.isSphericalCode.ncard_le_sphericalCodeMaxCard (by norm_num)

/-- Every strict spherical code `C` in `ℝ^d` has cardinality at most `strictKissingNumber d`. -/
theorem IsStrictSphericalCode.ncard_le_strictKissingNumber {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsStrictSphericalCode d C) :
    C.ncard ≤ strictKissingNumber d :=
  le_csSup (bddAbove_strictKissingCardSet d) ⟨C, hC.finite, rfl, hC⟩

/-- For every dimension `d : ℕ`, there exists a finite strict spherical code in `ℝ^d` attaining
cardinality `strictKissingNumber d`. -/
theorem exists_isStrictSphericalCode_ncard_eq_strictKissingNumber (d : ℕ) :
    ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = strictKissingNumber d ∧ IsStrictSphericalCode d C := by
  have h0 : (0 : ℕ) ∈ { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsStrictSphericalCode d C } :=
    ⟨∅, Set.finite_empty, Set.ncard_empty _, isStrictSphericalCode_iff.mpr ⟨by simp, by simp⟩⟩
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_strictKissingCardSet d)

/-- The strict kissing number satisfies $\sigma_d^> \le \sigma_d$. -/
theorem strictKissingNumber_le_kissingNumber (d : ℕ) :
    strictKissingNumber d ≤ EuclideanGeometry.kissingNumber d := by
  obtain ⟨C, _, hcard, hC⟩ := exists_isStrictSphericalCode_ncard_eq_strictKissingNumber d
  rw [← hcard, EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half]
  exact hC.isSphericalCode.ncard_le_sphericalCodeMaxCard (by norm_num)

/-- In every positive dimension `d ≥ 1`, `2 ≤ strictKissingNumber d`, witnessed by `{-e₀, e₀}`. -/
theorem two_le_strictKissingNumber {d : ℕ} (hd : 1 ≤ d) : 2 ≤ strictKissingNumber d := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, EuclideanSpace.single]
    nlinarith [norm_nonneg e₀]
  have hne : -e₀ ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h
    simp [e₀, EuclideanSpace.single] at h0
    norm_num at h0
  have hC : IsStrictSphericalCode d ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isStrictSphericalCode_iff]
    refine ⟨?_, ?_⟩
    · rintro x (rfl | rfl)
      · rw [norm_neg, he₀_norm]
      · exact he₀_norm
    · rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact absurd rfl hxy
      · rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀_norm]
        norm_num
      · rw [inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
        norm_num
      · exact absurd rfl hxy
  have hle := hC.ncard_le_strictKissingNumber
  rwa [Set.ncard_pair hne] at hle

/-- Any finite set of unit vectors in a `d`-dimensional real inner-product space with pairwise
inner products strictly below `1 / 2` has cardinality at most `strictKissingNumber d`. -/
theorem card_le_strictKissingNumber_of_inner_lt_half {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
    (hdim : Module.finrank ℝ V = d) {F : Finset V} (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ < 1 / 2) :
    F.card ≤ strictKissingNumber d := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_euclideanSpace d hdim
  let C : Set (EuclideanSpace ℝ (Fin d)) := e '' (F : Set V)
  have hC : IsStrictSphericalCode d C := by
    rw [isStrictSphericalCode_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [e.norm_map]
      exact hnorm u hu
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      rw [e.inner_map_map]
      exact hinner u hu v hv (fun h ↦ huv (congrArg e h))
  have hle := hC.ncard_le_strictKissingNumber
  rwa [Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset] at hle

end StrictKissingNumber

section StrictGrowth

private theorem approxErr_le_of_bestDen_lt {V : Type*} [NormedAddCommGroup V]
    {L : Submodule ℤ V} {α : V} {n q₀ q₁ q : ℕ} (hn1 : 1 ≤ n)
    (hq₀ : bestDen L α n = some q₀) (hq₁ : bestDen L α (n + 1) = some q₁)
    (hq1 : 1 ≤ q) (hqq₁ : q < q₁) :
    approxErr L α q₀ ≤ approxErr L α q := by
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · exact (bestDen_record hq₀ hq1 hlt).le
  · exact le_rfl
  · exact (bestDen_succ_spec hn1 hq₀ hq₁).2.2 q hgt hqq₁

/-- Growth of best approximation denominators via the strict kissing number (`thm:strict-growth` in
§4): $q_{n + \sigma_d^>} \ge q_n + q_{n + 1}$ whenever $q_{n + \sigma_d^>}$ is defined. -/
theorem bestDen_strictKissing_growth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] (α : V) {n : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + strictKissingNumber (Module.finrank ℝ V))).isSome) :
    bestDenVal L α n + bestDenVal L α (n + 1) ≤
      bestDenVal L α (n + strictKissingNumber (Module.finrank ℝ V)) := by
  classical
  let d : ℕ := Module.finrank ℝ V
  let M : ℕ := strictKissingNumber d
  have hdefM : (bestDen L α (n + M)).isSome := hdef
  have hM2 : 2 ≤ M := two_le_strictKissingNumber hd
  by_contra hlt
  have hcontr : bestDenVal L α (n + M) < bestDenVal L α n + bestDenVal L α (n + 1) :=
    lt_of_not_ge hlt
  let Q : ℕ → ℕ := fun i ↦ bestDenVal L α (n + i)
  have hQM_lt : Q M < Q 0 + Q 1 := by simpa [Q, M, d] using hcontr
  let r : ℕ → ℝ := fun i ↦ approxErr L α (Q i)
  have hsome : ∀ i ≤ M, bestDen L α (n + i) = some (Q i) := fun i hi ↦
    (bestDen_eq_some_bestDenVal_iff L α (n + i)).mpr
      (bestDen_isSome_of_le (by omega) (by omega) hdefM)
  have hQ_pos : ∀ i ≤ M, 1 ≤ Q i := fun i hi ↦
    one_le_of_bestDen_eq_some (by omega) (hsome i hi)
  have hQ_lt : ∀ {i j : ℕ}, i < j → j ≤ M → Q i < Q j := fun {i j} hij hjM ↦
    bestDen_lt_of_lt (by omega) (by omega) (hsome i (hij.le.trans hjM)) (hsome j hjM)
  have hr_lt : ∀ {i j : ℕ}, i < j → j ≤ M → r j < r i := fun {i j} hij hjM ↦
    approxErr_bestDen_gt_of_lt (by omega) (by omega) (hsome i (hij.le.trans hjM)) (hsome j hjM)
  have hr_le : ∀ {i j : ℕ}, i ≤ j → j ≤ M → r j ≤ r i := fun {i j} hij hjM ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · exact (hr_lt hlt_ij hjM).le
  have hrM_pos : 0 < r M := by
    by_contra hrM_le
    have hrM_eq : r M = 0 := le_antisymm (not_lt.mp hrM_le) (approxErr_nonneg L α (Q M))
    have hQM_mem : (Q M : ℤ) • α ∈ L := (approxErr_eq_zero_iff L α (Q M)).mp hrM_eq
    obtain ⟨P₁, hP₁L, hP₁eq⟩ := exists_mem_approxErr_eq L α (Q 1)
    have hQ1_lt_QM : Q 1 < Q M := hQ_lt (by omega) le_rfl
    have hdiff_pos : 1 ≤ Q M - Q 1 := by omega
    have hdiff_lt : Q M - Q 1 < Q 0 := by omega
    have hp_mem : (Q M : ℤ) • α - P₁ ∈ L := L.sub_mem hQM_mem hP₁L
    have herr_le : approxErr L α (Q M - Q 1) ≤ r 1 := by
      have heq : ((Q M - Q 1 : ℕ) : ℤ) • α - ((Q M : ℤ) • α - P₁) =
          - ((Q 1 : ℤ) • α - P₁) := by
        rw [Nat.cast_sub hQ1_lt_QM.le, sub_zsmul]
        abel
      calc approxErr L α (Q M - Q 1)
          ≤ ‖((Q M - Q 1 : ℕ) : ℤ) • α - ((Q M : ℤ) • α - P₁)‖ := approxErr_le α _ hp_mem
        _ = ‖(Q 1 : ℤ) • α - P₁‖ := by rw [heq, norm_neg]
        _ = r 1 := hP₁eq
    have herr_gt : r 0 < approxErr L α (Q M - Q 1) :=
      bestDen_record (hsome 0 (Nat.zero_le M)) hdiff_pos hdiff_lt
    have hr1_lt : r 1 < r 0 := hr_lt (by omega) (by omega)
    linarith
  have hr_pos : ∀ i ≤ M, 0 < r i := fun i hi ↦ lt_of_lt_of_le hrM_pos (hr_le hi le_rfl)
  let P : Fin (M + 1) → V := fun i ↦
    (exists_mem_approxErr_eq L α (Q i)).choose
  have hPL : ∀ i : Fin (M + 1), P i ∈ L := fun i ↦
    (exists_mem_approxErr_eq L α (Q i)).choose_spec.1
  let x : Fin (M + 1) → V := fun i ↦ (Q i : ℤ) • α - P i
  have hx_norm : ∀ i : Fin (M + 1), ‖x i‖ = r i := fun i ↦
    (exists_mem_approxErr_eq L α (Q i)).choose_spec.2
  let u : Fin (M + 1) → V := fun i ↦ (r i)⁻¹ • x i
  have hu_norm : ∀ i : Fin (M + 1), ‖u i‖ = 1 := fun i ↦ by
    have hri := hr_pos i (Nat.lt_succ_iff.mp i.isLt)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri.le), hx_norm i, inv_mul_cancel₀ hri.ne']
  have hpair_lt : ∀ i j : Fin (M + 1), i < j → ⟪u i, u j⟫_ℝ < 1 / 2 := fun i j hij ↦ by
    have hiM : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
    have hjM : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.isLt
    have hri := hr_pos i hiM
    have hrj := hr_pos j hjM
    have hQi_lt_Qj : Q i < Q j := hQ_lt hij hjM
    have hQ0_le_Qi : Q 0 ≤ Q i := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · simp [hi0]
      · exact (hQ_lt hi0 hiM).le
    have hQj_le_QM : Q j ≤ Q M := by
      rcases eq_or_lt_of_le hjM with hj_eq | hj_lt
      · simp [hj_eq]
      · exact (hQ_lt hj_lt le_rfl).le
    let q : ℕ := Q j - Q i
    have hq1 : 1 ≤ q := by omega
    have hq_lt_Q1 : q < Q 1 := by omega
    have hr0_le_q : r 0 ≤ approxErr L α q :=
      approxErr_le_of_bestDen_lt hn1 (hsome 0 (Nat.zero_le M)) (hsome 1 (by omega)) hq1 hq_lt_Q1
    have hq_le_norm : approxErr L α q ≤ ‖x i - x j‖ := by
      have heq : (q : ℤ) • α - (P j - P i) = x j - x i := by
        dsimp [x, q]
        rw [Nat.cast_sub hQi_lt_Qj.le, sub_zsmul]
        abel
      calc approxErr L α q
          ≤ ‖(q : ℤ) • α - (P j - P i)‖ := approxErr_le α q (L.sub_mem (hPL j) (hPL i))
        _ = ‖x j - x i‖ := by rw [heq]
        _ = ‖x i - x j‖ := norm_sub_rev (x j) (x i)
    have hr0_le_norm : r 0 ≤ ‖x i - x j‖ := hr0_le_q.trans hq_le_norm
    have hr0_sq_le : r 0 ^ 2 ≤ ‖x i - x j‖ ^ 2 :=
      pow_le_pow_left₀ (hr_pos 0 (Nat.zero_le M)).le hr0_le_norm 2
    by_contra hge
    have hhalf_le : 1 / 2 ≤ ⟪u i, u j⟫_ℝ := not_lt.mp hge
    have hinner_ge : r i * r j ≤ 2 * ⟪x i, x j⟫_ℝ := by
      have hu_eq : ⟪u i, u j⟫_ℝ = (r i)⁻¹ * ((r j)⁻¹ * ⟪x i, x j⟫_ℝ) := by
        dsimp [u]
        rw [real_inner_smul_left, real_inner_smul_right]
      rw [hu_eq] at hhalf_le
      have hmul := mul_le_mul_of_nonneg_left hhalf_le (mul_pos hri hrj).le
      have hlhs : r i * r j * (1 / 2) = r i * r j / 2 := by ring
      have hrhs : r i * r j * ((r i)⁻¹ * ((r j)⁻¹ * ⟪x i, x j⟫_ℝ)) = ⟪x i, x j⟫_ℝ := by
        field_simp [hri.ne', hrj.ne']
      linarith
    have hsq := norm_sub_sq_real (x i) (x j)
    rw [hx_norm i, hx_norm j] at hsq
    have hrj_lt_ri : r j < r i := hr_lt hij hjM
    have hri_le_r0 : r i ≤ r 0 := hr_le (Nat.zero_le i) hiM
    have hdiff_pos : 0 < r j * (r i - r j) := mul_pos hrj (sub_pos.mpr hrj_lt_ri)
    have hsq_lt : ‖x i - x j‖ ^ 2 < r i ^ 2 := by nlinarith
    have hri_sq_le : r i ^ 2 ≤ r 0 ^ 2 := pow_le_pow_left₀ hri.le hri_le_r0 2
    linarith
  have hinner_all : ∀ i j : Fin (M + 1), i ≠ j → ⟪u i, u j⟫_ℝ < 1 / 2 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · exact hpair_lt i j hlt_ij
    · rw [real_inner_comm]
      exact hpair_lt j i hgt_ij
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    have hlt1 : ⟪u i, u j⟫_ℝ < 1 / 2 := hinner_all i j hne
    have h1 : ⟪u i, u j⟫_ℝ = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, hu_norm j]
      norm_num
    linarith
  let F : Finset V := Finset.univ.image u
  have hcard : F.card = M + 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  have hF_norm : ∀ w ∈ F, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    exact hu_norm i
  have hF_inner : ∀ w₁ ∈ F, ∀ w₂ ∈ F, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ < 1 / 2 := by
    intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨j, -, rfl⟩
    exact hinner_all i j (fun h ↦ hne (congrArg u h))
  have hle := card_le_strictKissingNumber_of_inner_lt_half (V := V) rfl hF_norm hF_inner
  dsimp [M, d] at hcard
  omega

end StrictGrowth

section NearestNeighborFormula

variable {V : Type*} [NormedAddCommGroup V]

/-- Condition that the first `N` cosets `m • α + L` (`1 ≤ m ≤ N`) are pairwise distinct in `V / L`.
-/
def distinctCosets (L : Submodule ℤ V) (α : V) (N : ℕ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m ≤ N → 1 ≤ n → n ≤ N → m ≠ n → ((m : ℤ) - (n : ℤ)) • α ∉ L

/-- Definitional unfolding of `distinctCosets`. -/
theorem distinctCosets_def (L : Submodule ℤ V) (α : V) (N : ℕ) :
    distinctCosets L α N =
      (∀ m n : ℕ, 1 ≤ m → m ≤ N → 1 ≤ n → n ≤ N → m ≠ n → ((m : ℤ) - (n : ℤ)) • α ∉ L) := by
  rfl

/-- Characterization of `distinctCosets`. -/
@[simp]
theorem distinctCosets_iff {L : Submodule ℤ V} {α : V} {N : ℕ} :
    distinctCosets L α N ↔
      ∀ m n : ℕ, 1 ≤ m → m ≤ N → 1 ≤ n → n ≤ N → m ≠ n → ((m : ℤ) - (n : ℤ)) • α ∉ L := by
  exact Iff.rfl

/-- Formula for the nearest-neighbour distance $\delta_{i,N}$ when the first `N` cosets are
distinct (`eq:delta-formula` in `prop:distance-formula`, §5). -/
theorem nearestNeighborDist_eq_min [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (α : V) {N i : ℕ} (hN : 2 ≤ N) (hdist : distinctCosets L α N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    nearestNeighborDist L α N i =
      min (ZLattice.minNorm L) (truncMinErr L α (max (i - 1) (N - i))) := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let M : ℕ := max (i - 1) (N - i)
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · obtain ⟨l₀, hl₀L, hl₀0, hl₀norm⟩ := ZLattice.exists_mem_ne_zero_norm_eq_minNorm L
      have hle := nearestNeighborDist_le (L := L) (α := α) (N := N) (n := i) ⟨hi1, hiN⟩ hl₀L
        (by simpa using hl₀0)
      simpa [hl₀norm] using hle
    · obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq L α hM1
      rw [← hqeq]
      have hq1 : 1 ≤ q := hq.1
      have hqM : q ≤ M := hq.2
      have hbranch : q ≤ i - 1 ∨ q ≤ N - i := by dsimp [M] at hqM; omega
      obtain ⟨m, hm1, hmN, hmi, hdiff_abs⟩ :
          ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ m ≠ i ∧ ((m : ℤ) - (i : ℤ)).natAbs = q := by
        rcases hbranch with hle_left | hle_right
        · refine ⟨i - q, by omega, by omega, by omega, ?_⟩
          have hsub : ((i - q : ℕ) : ℤ) - (i : ℤ) = -(q : ℤ) := by
            rw [Nat.cast_sub (by omega : q ≤ i)]
            ring
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
        · refine ⟨i + q, by omega, by omega, by omega, ?_⟩
          have hadd : ((i + q : ℕ) : ℤ) - (i : ℤ) = (q : ℤ) := by
            push_cast
            ring
          rw [hadd, Int.natAbs_natCast]
      obtain ⟨l, hlL, hlnorm⟩ := exists_mem_approxErr_natAbs_eq L α ((m : ℤ) - (i : ℤ))
      have hne : ((m : ℤ) - (i : ℤ)) • α + l ≠ 0 := fun h0 ↦ by
        have hmem : ((m : ℤ) - (i : ℤ)) • α ∈ L := by
          have heq : ((m : ℤ) - (i : ℤ)) • α = -l := eq_neg_of_add_eq_zero_left h0
          rw [heq]
          exact L.neg_mem hlL
        exact hdist m i hm1 hmN hi1 hiN hmi hmem
      have hle := nearestNeighborDist_le (L := L) (α := α) (N := N) (n := i) ⟨hm1, hmN⟩ hlL hne
      rwa [hlnorm, hdiff_abs] at hle
  · refine le_nearestNeighborDist hd L α hi1 hiN ?_
    rintro r ⟨m, hm, l, hlL, hne, rfl⟩
    by_cases hmi : m = i
    · subst hmi
      have hl0 : l ≠ 0 := by simpa using hne
      simpa using le_trans (min_le_left _ _) (ZLattice.minNorm_le_norm hlL hl0)
    · let k : ℤ := (m : ℤ) - (i : ℤ)
      let q : ℕ := k.natAbs
      have hq1 : 1 ≤ q := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hmi))
      have hqM : q ≤ M := by
        dsimp [q, k, M]
        have hm1 := hm.1
        have hmN := hm.2
        omega
      have h1 : truncMinErr L α M ≤ approxErr L α q := truncMinErr_le hq1 hqM
      have h2 : approxErr L α q ≤ ‖k • α + l‖ := approxErr_natAbs_le L α k hlL
      exact (min_le_right _ _).trans (h1.trans h2)

/-- Indices `j ≥ 1` of best approximation denominators $q_j$ lying in `(N / 2, N - 1]`. -/
def bestDenIdxInInterval (L : Submodule ℤ V) (α : V) (N : ℕ) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1}

/-- Definitional unfolding of `bestDenIdxInInterval`. -/
theorem bestDenIdxInInterval_def (L : Submodule ℤ V) (α : V) (N : ℕ) :
    bestDenIdxInInterval L α N =
      {j : ℕ | 1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1} := by rfl

/-- Membership characterization for `bestDenIdxInInterval`. -/
@[simp]
theorem mem_bestDenIdxInInterval_iff {L : Submodule ℤ V} {α : V} {N j : ℕ} :
    j ∈ bestDenIdxInInterval L α N ↔
      1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1 := by exact Iff.rfl

private theorem le_of_bestDen_eq_some {L : Submodule ℤ V} {α : V} :
    ∀ {j q : ℕ}, 1 ≤ j → bestDen L α j = some q → j ≤ q
  | 0, _, hj, _ => by omega
  | 1, q, _, h => by simp at h; omega
  | k + 2, q, _, h => by
      have hpred : (bestDen L α (k + 1)).isSome :=
        bestDen_isSome_pred (by omega) (by simp [h])
      obtain ⟨qp, hqp⟩ := Option.isSome_iff_exists.mp hpred
      have hk := le_of_bestDen_eq_some (by omega) hqp
      have hlt := (bestDen_succ_spec (by omega) hqp h).1
      omega

/-- `bestDenIdxInInterval L α N` is finite. -/
theorem finite_bestDenIdxInInterval (L : Submodule ℤ V) (α : V) (N : ℕ) :
    (bestDenIdxInInterval L α N).Finite := by
  refine (Set.finite_Icc 1 (N - 1)).subset fun j hj ↦ ?_
  rw [mem_bestDenIdxInInterval_iff] at hj
  rcases hj with ⟨hj1, q, hq, _, hqN⟩
  exact ⟨hj1, (le_of_bestDen_eq_some hj1 hq).trans hqN⟩

/-- Indices `j ≥ 1` of best approximation denominators $q_j$ in `(N / 2, N - 1]` with
$r_j < \lambda_1(\mathcal{L})$. -/
def bestDenStrictIdxInInterval (L : Submodule ℤ V) (α : V) (N : ℕ) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1 ∧
    bestDenErr L α j < ZLattice.minNorm L}

/-- Definitional unfolding of `bestDenStrictIdxInInterval`. -/
theorem bestDenStrictIdxInInterval_def (L : Submodule ℤ V) (α : V) (N : ℕ) :
    bestDenStrictIdxInInterval L α N =
      {j : ℕ | 1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1 ∧
        bestDenErr L α j < ZLattice.minNorm L} := by rfl

/-- Membership characterization for `bestDenStrictIdxInInterval`. -/
@[simp]
theorem mem_bestDenStrictIdxInInterval_iff {L : Submodule ℤ V} {α : V} {N j : ℕ} :
    j ∈ bestDenStrictIdxInInterval L α N ↔
      1 ≤ j ∧ ∃ q : ℕ, bestDen L α j = some q ∧ N / 2 < q ∧ q ≤ N - 1 ∧
        bestDenErr L α j < ZLattice.minNorm L := by exact Iff.rfl

/-- `bestDenStrictIdxInInterval L α N` is finite. -/
theorem finite_bestDenStrictIdxInInterval (L : Submodule ℤ V) (α : V) (N : ℕ) :
    (bestDenStrictIdxInInterval L α N).Finite := by
  refine (finite_bestDenIdxInInterval L α N).subset fun j hj ↦ ?_
  rw [mem_bestDenStrictIdxInInterval_iff] at hj
  rw [mem_bestDenIdxInInterval_iff]
  rcases hj with ⟨hj1, q, hq, hq1, hq2, _⟩
  exact ⟨hj1, q, hq, hq1, hq2⟩

private theorem image_max_sub_Icc (N : ℕ) (hN : 2 ≤ N) :
    (fun i : ℕ ↦ max (i - 1) (N - i)) '' Set.Icc 1 N = Set.Icc (N / 2) (N - 1) := by
  ext m
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hi1, hiN⟩, rfl⟩
    omega
  · rintro ⟨hm1, hm2⟩
    refine ⟨m + 1, ⟨by omega, by omega⟩, ?_⟩
    omega

private theorem lt_min_iff_of_le {c a b : ℝ} (hab : a ≤ b) :
    min c a < min c b ↔ a < b ∧ a < c := by
  constructor
  · intro h
    by_cases hac : c ≤ a
    · have hcb : c ≤ b := hac.trans hab
      rw [min_eq_left hac, min_eq_left hcb] at h
      exact absurd h (lt_irrefl c)
    · have hac' : a < c := not_le.mp hac
      rw [min_eq_right hac'.le] at h
      exact ⟨(lt_min_iff.mp h).2, hac'⟩
  · rintro ⟨hab', hac⟩
    rw [min_eq_right hac.le]
    exact lt_min_iff.mpr ⟨hac, hab'⟩

private theorem exists_bestDen_eq_truncMinErr (L : Submodule ℤ V) (α : V) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ k q : ℕ, 1 ≤ k ∧ bestDen L α k = some q ∧ q ≤ m ∧
      approxErr L α q = truncMinErr L α m := by
  classical
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ ∃ q : ℕ, bestDen L α k = some q ∧ q ≤ m}
  have h1S : 1 ∈ S := ⟨le_rfl, 1, bestDen_one L α, hm⟩
  have hS_sub : S ⊆ Set.Icc 1 m := fun k hk ↦ by
    rcases hk with ⟨hk1, q, hq, hqm⟩
    exact ⟨hk1, (le_of_bestDen_eq_some hk1 hq).trans hqm⟩
  have hS_fin : S.Finite := (Set.finite_Icc 1 m).subset hS_sub
  let k : ℕ := hS_fin.toFinset.max' ⟨1, hS_fin.mem_toFinset.mpr h1S⟩
  have hkS : k ∈ S := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
  rcases hkS with ⟨hk1, q, hq, hqm⟩
  have hq1 : 1 ≤ q := one_le_of_bestDen_eq_some hk1 hq
  refine ⟨k, q, hk1, hq, hqm, ?_⟩
  obtain ⟨q', hq', hq'eq⟩ := exists_mem_truncMinErr_eq L α hm
  have hle : truncMinErr L α m ≤ approxErr L α q := truncMinErr_le hq1 hqm
  refine le_antisymm ?_ hle
  by_contra hlt
  have hq'_lt : approxErr L α q' < approxErr L α q := by
    rw [hq'eq]
    exact not_le.mp hlt
  rcases lt_trichotomy q' q with hlt_q | rfl | hgt_q
  · have := bestDen_record hq hq'.1 hlt_q
    linarith
  · exact (lt_irrefl _ hq'_lt)
  · have hsome : (bestDen L α (k + 1)).isSome :=
      (bestDen_succ_isSome_iff hk1 hq).mpr ⟨q', hgt_q, hq'_lt⟩
    obtain ⟨qn, hqn⟩ := Option.isSome_iff_exists.mp hsome
    have hspec := bestDen_succ_spec hk1 hq hqn
    have hqn_le : qn ≤ q' := by
      by_contra hq'_lt_qn
      have := hspec.2.2 q' hgt_q (not_le.mp hq'_lt_qn)
      linarith
    have hk1S : k + 1 ∈ S := ⟨by omega, qn, hqn, hqn_le.trans hq'.2⟩
    have hk_ge : k + 1 ≤ k := Finset.le_max' _ _ (hS_fin.mem_toFinset.mpr hk1S)
    omega

private theorem truncMinErr_lt_pred_iff (L : Submodule ℤ V) (α : V) {m : ℕ} (hm : 2 ≤ m) :
    truncMinErr L α m < truncMinErr L α (m - 1) ↔
      ∃ j : ℕ, 1 ≤ j ∧ bestDen L α j = some m := by
  constructor
  · intro hlt
    obtain ⟨j, q, hj1, hqj, hqm, hqeq⟩ := exists_bestDen_eq_truncMinErr L α (by omega : 1 ≤ m)
    have hqm1 : ¬ q ≤ m - 1 := fun h ↦ by
      have hle := truncMinErr_le (L := L) (α := α) (one_le_of_bestDen_eq_some hj1 hqj) h
      linarith
    have hq_eq : q = m := by omega
    subst hq_eq
    exact ⟨j, hj1, hqj⟩
  · rintro ⟨j, hj1, hjm⟩
    obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq L α (by omega : 1 ≤ m - 1)
    have hq_lt : q < m := by have := hq.2; omega
    have hrec : approxErr L α m < approxErr L α q := bestDen_record hjm hq.1 hq_lt
    have hle : truncMinErr L α m ≤ approxErr L α m := truncMinErr_le (by omega) le_rfl
    linarith

private theorem truncMinErr_eq_bestDenErr_of_eq_some (L : Submodule ℤ V) (α : V) {j m : ℕ}
    (hj1 : 1 ≤ j) (hj : bestDen L α j = some m) :
    truncMinErr L α m = bestDenErr L α j := by
  rw [bestDenErr_def, bestDenVal_eq_of_eq_some hj]
  have hm1 : 1 ≤ m := one_le_of_bestDen_eq_some hj1 hj
  refine le_antisymm (truncMinErr_le hm1 le_rfl) ?_
  obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq L α hm1
  rw [← hqeq]
  rcases eq_or_lt_of_le hq.2 with rfl | hlt
  · exact le_rfl
  · exact (bestDen_record hj hq.1 hlt).le

private theorem ncard_image_antitone_Icc (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hanti : ∀ ⦃x y : ℕ⦄, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x) :
    (f '' Set.Icc a b).ncard =
      1 + {m : ℕ | m ∈ Set.Icc (a + 1) b ∧ f m < f (m - 1)}.ncard := by
  classical
  let J : Set ℕ := {m : ℕ | m ∈ Set.Icc (a + 1) b ∧ f m < f (m - 1)}
  let S : Set ℕ := insert a J
  have hJ_sub : J ⊆ Set.Icc (a + 1) b := fun _ hm ↦ hm.1
  have hJ_fin : J.Finite := (Set.finite_Icc (a + 1) b).subset hJ_sub
  have ha_not : a ∉ J := fun ha ↦ by have := ha.1.1; omega
  have hS_sub : S ⊆ Set.Icc a b := by
    rintro m (rfl | hm)
    · exact ⟨le_rfl, hab⟩
    · exact ⟨by have := hm.1.1; omega, hm.1.2⟩
  have hS_inj : Set.InjOn f S := fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hy_mem : y ∈ J := by
        rcases hy with rfl | hyJ
        · have := (hS_sub hx).1; omega
        · exact hyJ
      rcases hS_sub hx with ⟨hx1, hx2⟩
      rcases hy_mem.1 with ⟨hy1, hy2⟩
      have hle : f (y - 1) ≤ f x := hanti hx1 (by omega) (by omega)
      linarith [hy_mem.2]
    · rfl
    · have hx_mem : x ∈ J := by
        rcases hx with rfl | hxJ
        · have := (hS_sub hy).1; omega
        · exact hxJ
      rcases hS_sub hy with ⟨hy1, hy2⟩
      rcases hx_mem.1 with ⟨hx1, hx2⟩
      have hle : f (x - 1) ≤ f y := hanti hy1 (by omega) (by omega)
      linarith [hx_mem.2]
  have himg : f '' S = f '' Set.Icc a b := by
    refine le_antisymm (Set.image_mono hS_sub) ?_
    rintro _ ⟨m, hm, rfl⟩
    have hex : ∃ t : ℕ, a ≤ t ∧ t ≤ m ∧ f t = f m := ⟨m, hm.1, le_rfl, rfl⟩
    let t₀ : ℕ := Nat.find hex
    have ht₀ : a ≤ t₀ ∧ t₀ ≤ m ∧ f t₀ = f m := Nat.find_spec hex
    by_cases ht₀a : t₀ = a
    · exact ⟨a, Or.inl rfl, by rw [← ht₀a, ht₀.2.2]⟩
    · have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀a)
      have hprev_le : f t₀ ≤ f (t₀ - 1) :=
        hanti (by omega) (by omega) (ht₀.2.1.trans hm.2)
      have hprev_ne : f (t₀ - 1) ≠ f m := fun heq ↦
        Nat.find_min hex (by omega : t₀ - 1 < t₀) ⟨by omega, by omega, heq⟩
      have ht₀J : t₀ ∈ J := ⟨⟨by omega, ht₀.2.1.trans hm.2⟩,
        lt_of_le_of_ne hprev_le (by rw [ht₀.2.2]; exact Ne.symm hprev_ne)⟩
      exact ⟨t₀, Or.inr ht₀J, ht₀.2.2⟩
  rw [← himg, hS_inj.ncard_image, Set.ncard_insert_of_notMem ha_not hJ_fin, add_comm]

/-- Exact formula for the number of distinct nearest-neighbour distances when the first `N` cosets
are distinct (`eq:g-formula` in `prop:distance-formula`, §5). -/
theorem numNearestNeighborDists_eq_one_add_ncard [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (α : V) {N : ℕ} (hN : 2 ≤ N) (hdist : distinctCosets L α N) :
    numNearestNeighborDists L α N = 1 + (bestDenStrictIdxInInterval L α N).ncard := by
  let f : ℕ → ℝ := fun m ↦ min (ZLattice.minNorm L) (truncMinErr L α m)
  have himg_eq : (nearestNeighborDist L α N) '' Set.Icc 1 N = f '' Set.Icc (N / 2) (N - 1) := by
    rw [← image_max_sub_Icc N hN, Set.image_image]
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (nearestNeighborDist_eq_min hd L α hN hdist hi.1 hi.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, nearestNeighborDist_eq_min hd L α hN hdist hi.1 hi.2⟩
  have hm0 : 1 ≤ N / 2 := by omega
  have hanti : ∀ ⦃x y : ℕ⦄, N / 2 ≤ x → x ≤ y → y ≤ N - 1 → f y ≤ f x := fun x y hx hxy _ ↦
    min_le_min le_rfl (truncMinErr_antitone L α (hm0.trans hx) hxy)
  have hcount := ncard_image_antitone_Icc f (by omega : N / 2 ≤ N - 1) hanti
  let J : Set ℕ := {m : ℕ | m ∈ Set.Icc (N / 2 + 1) (N - 1) ∧ f m < f (m - 1)}
  have hbij_img : bestDenVal L α '' bestDenStrictIdxInInterval L α N = J := by
    ext m
    simp only [Set.mem_image, mem_bestDenStrictIdxInInterval_iff, J, Set.mem_ofPred_eq,
      Set.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hj1, q, hqj, hq_lo, hq_hi, herr⟩, rfl⟩
      rw [bestDenVal_eq_of_eq_some hqj]
      have hm2 : 2 ≤ q := by omega
      have htrunc_eq : truncMinErr L α q = bestDenErr L α j :=
        truncMinErr_eq_bestDenErr_of_eq_some L α hj1 hqj
      have htrunc_lt : truncMinErr L α q < truncMinErr L α (q - 1) :=
        (truncMinErr_lt_pred_iff L α hm2).mpr ⟨j, hj1, hqj⟩
      refine ⟨⟨by omega, hq_hi⟩, ?_⟩
      change min (ZLattice.minNorm L) (truncMinErr L α q) <
        min (ZLattice.minNorm L) (truncMinErr L α (q - 1))
      rw [lt_min_iff_of_le (truncMinErr_antitone L α (by omega : 1 ≤ q - 1) (by omega))]
      exact ⟨htrunc_lt, htrunc_eq ▸ herr⟩
    · rintro ⟨⟨hm_lo, hm_hi⟩, hfm⟩
      have hm2 : 2 ≤ m := by omega
      change min (ZLattice.minNorm L) (truncMinErr L α m) <
        min (ZLattice.minNorm L) (truncMinErr L α (m - 1)) at hfm
      rw [lt_min_iff_of_le (truncMinErr_antitone L α (by omega : 1 ≤ m - 1) (by omega))] at hfm
      obtain ⟨j, hj1, hjm⟩ := (truncMinErr_lt_pred_iff L α hm2).mp hfm.1
      have htrunc_eq := truncMinErr_eq_bestDenErr_of_eq_some L α hj1 hjm
      refine ⟨j, ⟨hj1, m, hjm, by omega, hm_hi, htrunc_eq ▸ hfm.2⟩, ?_⟩
      exact bestDenVal_eq_of_eq_some hjm
  have hbij_inj : Set.InjOn (bestDenVal L α) (bestDenStrictIdxInInterval L α N) := by
    rintro j₁ hj₁ j₂ hj₂ heq
    rw [mem_bestDenStrictIdxInInterval_iff] at hj₁ hj₂
    rcases hj₁ with ⟨hj₁1, q₁, hqj₁, _⟩
    rcases hj₂ with ⟨hj₂1, q₂, hqj₂, _⟩
    rw [bestDenVal_eq_of_eq_some hqj₁, bestDenVal_eq_of_eq_some hqj₂] at heq
    subst heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd (bestDen_lt_of_lt hj₁1 hlt hqj₁ hqj₂) (lt_irrefl q₁)
    · rfl
    · exact absurd (bestDen_lt_of_lt hj₂1 hgt hqj₂ hqj₁) (lt_irrefl q₁)
  rw [numNearestNeighborDists_def, himg_eq, hcount]
  congr 1
  change J.ncard = (bestDenStrictIdxInInterval L α N).ncard
  rw [← hbij_img, hbij_inj.ncard_image]

/-- Upper bound for the number of distinct nearest-neighbour distances in terms of all best
approximation denominators in `(N / 2, N - 1]` (`eq:g-formula-upper` in `prop:distance-formula`,
§5). -/
theorem numNearestNeighborDists_le_one_add_ncard [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (α : V) {N : ℕ} (hN : 2 ≤ N) (hdist : distinctCosets L α N) :
    numNearestNeighborDists L α N ≤ 1 + (bestDenIdxInInterval L α N).ncard := by
  rw [numNearestNeighborDists_eq_one_add_ncard hd L α hN hdist]
  refine Nat.add_le_add_left (Set.ncard_le_ncard (fun j hj ↦ ?_)
    (finite_bestDenIdxInInterval L α N)) 1
  rw [mem_bestDenStrictIdxInInterval_iff] at hj
  rw [mem_bestDenIdxInInterval_iff]
  rcases hj with ⟨hj1, q, hq, hq1, hq2, _⟩
  exact ⟨hj1, q, hq, hq1, hq2⟩

end NearestNeighborFormula

section CountingAndBounds

variable {V : Type*} [NormedAddCommGroup V]

/-- General interval-counting lemma (§5): any step bound $q_{n+M} \ge q_n + q_{n+1}$ ($M \ge 1$)
forces at most `M` best approximation denominators in `(N / 2, N - 1]`. -/
theorem card_bestDenIdxInInterval_le_of_step (L : Submodule ℤ V) (α : V) {N M : ℕ}
    (hM : 1 ≤ M)
    (hstep : ∀ n : ℕ, 1 ≤ n → (bestDen L α (n + M)).isSome →
      bestDenVal L α n + bestDenVal L α (n + 1) ≤ bestDenVal L α (n + M)) :
    (bestDenIdxInInterval L α N).ncard ≤ M := by
  by_contra hgt
  have hcard : M + 1 ≤ (bestDenIdxInInterval L α N).ncard := Nat.lt_of_not_ge hgt
  have hS_fin := finite_bestDenIdxInInterval L α N
  have hS_ne : (bestDenIdxInInterval L α N).Nonempty := by
    rw [← Set.ncard_pos hS_fin]
    omega
  let n : ℕ :=
    hS_fin.toFinset.min' ⟨hS_ne.some, hS_fin.mem_toFinset.mpr hS_ne.some_mem⟩
  have hnS : n ∈ bestDenIdxInInterval L α N := hS_fin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hn_le : ∀ j ∈ bestDenIdxInInterval L α N, n ≤ j := fun j hj ↦
    Finset.min'_le _ j (hS_fin.mem_toFinset.mpr hj)
  have hex_ge : ∃ j ∈ bestDenIdxInInterval L α N, n + M ≤ j := by
    by_contra hnone
    have hsub : bestDenIdxInInterval L α N ⊆ (Finset.Ico n (n + M) : Set ℕ) := fun j hj ↦ by
      have hj_lt : j < n + M := not_le.mp fun hle ↦ hnone ⟨j, hj, hle⟩
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hn_le j hj, hj_lt⟩)
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Ico] at hle
    omega
  obtain ⟨j, hjS, hnj⟩ := hex_ge
  rw [mem_bestDenIdxInInterval_iff] at hnS hjS
  rcases hnS with ⟨hn1, qn, hqn, hqn_lo, _⟩
  rcases hjS with ⟨_, qj, hqj, _, hqj_hi⟩
  have hnM_some : (bestDen L α (n + M)).isSome :=
    bestDen_isSome_of_le (by omega) hnj (by simp [hqj])
  obtain ⟨qM, hqM⟩ := Option.isSome_iff_exists.mp hnM_some
  have hn1_some : (bestDen L α (n + 1)).isSome :=
    bestDen_isSome_of_le (by omega) (by omega : n + 1 ≤ n + M) hnM_some
  obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp hn1_some
  have hqn_lt_q1 : qn < q1 := bestDen_lt_of_lt hn1 (by omega) hqn hq1
  have hqM_le_qj : qM ≤ qj := by
    rcases eq_or_lt_of_le hnj with rfl | hlt_nj
    · rw [hqj] at hqM
      exact (Option.some.inj hqM).symm.le
    · exact (bestDen_lt_of_lt (by omega) hlt_nj hqM hqj).le
  have hstep_n := hstep n hn1 hnM_some
  rw [bestDenVal_eq_of_eq_some hqn, bestDenVal_eq_of_eq_some hq1,
    bestDenVal_eq_of_eq_some hqM] at hstep_n
  omega

/-- Finite-order reduction (§5): if the first `N` cosets `m • α + L` are not pairwise distinct,
then all nearest-neighbour distances are equal, so $g_N(\alpha, \mathcal{L}) = 1$. -/
theorem numNearestNeighborDists_eq_one_of_not_distinctCosets (L : Submodule ℤ V) (α : V) {N : ℕ}
    (hN : 2 ≤ N) (hnot : ¬ distinctCosets L α N) :
    numNearestNeighborDists L α N = 1 := by
  rw [distinctCosets_iff] at hnot
  push Not at hnot
  obtain ⟨m₀, n₀, hm₀1, hm₀N, hn₀1, hn₀N, hne, hmem⟩ := hnot
  let T : ℕ := ((m₀ : ℤ) - (n₀ : ℤ)).natAbs
  have hT1 : 1 ≤ T := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hTN : T ≤ N := by dsimp [T]; omega
  have hT_mem : (T : ℤ) • α ∈ L := by
    rcases Int.natAbs_eq ((m₀ : ℤ) - (n₀ : ℤ)) with hpos | hneg
    · have heq : (T : ℤ) = (m₀ : ℤ) - (n₀ : ℤ) := hpos.symm
      rwa [heq]
    · have heq : (T : ℤ) = -((m₀ : ℤ) - (n₀ : ℤ)) := by omega
      rw [heq, neg_zsmul]
      exact L.neg_mem hmem
  have hsub : ∀ n₁ n₂ : ℕ, nnDiffSet L α N n₁ ⊆ nnDiffSet L α N n₂ := by
    intro n₁ n₂ r hr
    rw [mem_nnDiffSet_iff] at hr ⊢
    rcases hr with ⟨m, hm, l, hlL, hne_v, rfl⟩
    let a : ℤ := (m : ℤ) - (n₁ : ℤ) + (n₂ : ℤ) - 1
    let rem : ℤ := a % (T : ℤ)
    let quo : ℤ := a / (T : ℤ)
    have hT_int : (0 : ℤ) < T := by exact_mod_cast hT1
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg a hT_int.ne'
    have hrem_lt : rem < T := Int.emod_lt_of_pos a hT_int
    let m' : ℕ := rem.toNat + 1
    have hm'1 : 1 ≤ m' := by omega
    have hm'N : m' ≤ N := by
      have : rem.toNat < T := by omega
      omega
    have hm'_eq : (m' : ℤ) - 1 = rem := by dsimp [m']; omega
    have ha_eq : (T : ℤ) * quo + rem = a := Int.mul_ediv_add_emod a (T : ℤ)
    have hcoeff : (m : ℤ) - (n₁ : ℤ) = ((m' : ℤ) - (n₂ : ℤ)) + quo * (T : ℤ) := by
      dsimp [a] at ha_eq
      linarith
    let l' : V := l + quo • ((T : ℤ) • α)
    have hl'L : l' ∈ L := L.add_mem hlL (L.smul_mem quo hT_mem)
    have hvec_eq : ((m : ℤ) - (n₁ : ℤ)) • α + l = ((m' : ℤ) - (n₂ : ℤ)) • α + l' := by
      dsimp [l']
      rw [hcoeff, add_zsmul, mul_zsmul]
      abel
    refine ⟨m', ⟨hm'1, hm'N⟩, l', hl'L, ?_, ?_⟩
    · rwa [← hvec_eq]
    · rw [hvec_eq]
  have hdist_eq : ∀ n : ℕ, nearestNeighborDist L α N n = nearestNeighborDist L α N 1 := fun n ↦ by
    rw [nearestNeighborDist_def, nearestNeighborDist_def]
    congr 1
    exact le_antisymm (hsub n 1) (hsub 1 n)
  have himg_eq :
      (nearestNeighborDist L α N) '' Set.Icc 1 N = {nearestNeighborDist L α N 1} := by
    ext r
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, _, rfl⟩
      exact hdist_eq n
    · rintro rfl
      exact ⟨1, ⟨le_rfl, by omega⟩, hdist_eq 1⟩
  rw [numNearestNeighborDists_def, himg_eq, Set.ncard_singleton]

/-- Strict kissing-number bound on nearest-neighbour distances (`eq:kissing-distance-bound` in §6):
$g_N(\alpha, \mathcal{L}) \le \sigma_d^> + 1$. -/
theorem numNearestNeighborDists_le_strictKissingNumber_add_one [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ strictKissingNumber (Module.finrank ℝ V) + 1 := by
  by_cases hdist : distinctCosets L α N
  · have h1 := numNearestNeighborDists_le_one_add_ncard hd L α hN hdist
    have h2 := card_bestDenIdxInInterval_le_of_step L α (N := N)
      (by linarith [two_le_strictKissingNumber hd])
      (fun n hn1 hdef ↦ bestDen_strictKissing_growth hd L α hn1 hdef)
    omega
  · rw [numNearestNeighborDists_eq_one_of_not_distinctCosets L α hN hdist]
    omega

/-- Kissing-number bound on nearest-neighbour distances (`eq:kissing-distance-bound` in §6):
$g_N(\alpha, \mathcal{L}) \le \sigma_d + 1$. -/
theorem numNearestNeighborDists_le_kissingNumber_add_one [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ EuclideanGeometry.kissingNumber (Module.finrank ℝ V) + 1 :=
  (numNearestNeighborDists_le_strictKissingNumber_add_one hd L α hN).trans
    (Nat.add_le_add_right (strictKissingNumber_le_kissingNumber _) 1)

end CountingAndBounds

end Papers.arxiv_2608_01443
