module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2606_08455.Connectedness

/-!
# Interval Density and Half-Line Total Boundedness on `ℝ`

This module formalizes Lemmas 1 and 2 ( and ) of Douglas S.
Bridges, *On Constructive Connectedness Properties* (`arXiv:2606.08455v1`), Subsection *Types of
connectedness*:

1. **Interval density for D-connected sets**: every D-connected subset `S ⊆ ℝ`
   containing `a` and `b` satisfies `[a, b] ⊆ S` (proved via clopen half-line cuts in `↥S`),
   and in particular `S ∩ [a, b]` is dense in `[a, b]`.
2. **Half-line total boundedness and local total boundedness**: the explicit
   constructive $\varepsilon/3$-approximation argument proving that whenever `S ∩ [a, b]` is dense
   in `[a, b]`, `x ∈ [a, b]`, `r > b - a`, and `S ∩ [a - r, a + r]` is totally bounded, the cut
   `S ∩ (-∞, x] ∩ [a - r, a + r]` (and symmetrically `S ∩ [x, ∞) ∩ [b - r, b + r]`) is totally
   bounded; hence `S ∩ (-∞, x]` and `S ∩ [x, ∞)` are locally totally bounded and located. We also
   prove the literal bounded version when `S ⊆ closure (S ∩ [a, b])`.

## Main declarations

- `Papers.arxiv_2606_08455.Icc_subset_closure_inter_iff_dense`,
  `Papers.arxiv_2606_08455.Icc_subset_closure_inter_iff_forall_dist_lt`,
  `Papers.arxiv_2606_08455.IsDConnected.Icc_subset`,
  `Papers.arxiv_2606_08455.IsDConnected.Icc_subset_closure_inter`,
  `Papers.arxiv_2606_08455.IsDConnected.dense_inter_Icc`,
  `Papers.arxiv_2606_08455.IsDConnected.exists_mem_inter_Icc_dist_lt`:
  interval-density bridges and Lemma .
- `Papers.arxiv_2606_08455.totallyBounded_inter_Iic_inter_Icc_of_dense_Icc`,
  `Papers.arxiv_2606_08455.totallyBounded_inter_Ici_inter_Icc_of_dense_Icc`,
  `Papers.arxiv_2606_08455.isLocallyTotallyBounded_inter_Iic_of_dense_Icc`,
  `Papers.arxiv_2606_08455.isLocallyTotallyBounded_inter_Ici_of_dense_Icc`,
  `Papers.arxiv_2606_08455.isLocallyTotallyBounded_inter_Iic_and_Ici_of_dense_Icc`,
  `Papers.arxiv_2606_08455.isLocated_inter_Iic_of_dense_Icc`,
  `Papers.arxiv_2606_08455.isLocated_inter_Ici_of_dense_Icc`,
  `Papers.arxiv_2606_08455.subset_Icc_of_subset_closure_inter_Icc`,
  `Papers.arxiv_2606_08455.totallyBounded_inter_Iic_and_Ici_of_dense_self`:
  constructive $\varepsilon/3$-approximation proof, repaired local total boundedness, locatedness
  for half-line cuts, and literal bounded case of Lemma .

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), `\subsection{Types of connectedness}`:
  -  (ll. 132–136): `IsDConnected.Icc_subset_closure_inter`,
    `IsDConnected.dense_inter_Icc`, `IsDConnected.exists_mem_inter_Icc_dist_lt`.
  -  (ll. 138–195): `totallyBounded_inter_Iic_inter_Icc_of_dense_Icc`,
    `isLocallyTotallyBounded_inter_Iic_of_dense_Icc`,
    `isLocallyTotallyBounded_inter_Ici_of_dense_Icc`,
    `isLocallyTotallyBounded_inter_Iic_and_Ici_of_dense_Icc`,
    `totallyBounded_inter_Iic_and_Ici_of_dense_self`.

## Formalization Notes

- Lemma  (ll. 140–142, 178) writes "$S \cap [a, b]$ is dense in $S$" while its
  proof and Theorem 1 (ll. 178, 223) require density in `[a, b]`, and states total boundedness of
  `S ∩ (-∞, x]` and `S ∩ [x, ∞)` where the proof establishes local total boundedness (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_08455

open Metric Set

/-! ### Interval Density for D-Connected Subsets of `ℝ` -/

section IntervalDensity

/-- Equivalence between `Icc a b ⊆ closure (S ∩ Icc a b)` and subspace density of
`S ∩ Icc a b` inside `↥(Icc a b)`. -/
theorem Icc_subset_closure_inter_iff_dense {S : Set ℝ} {a b : ℝ} :
    Set.Icc a b ⊆ closure (S ∩ Set.Icc a b) ↔
      Dense ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Icc a b)) := by
  constructor
  · intro h ⟨x, hx⟩
    rw [mem_closure_subtype_iff_image]
    have himg : (Subtype.val : ↥(Set.Icc a b) → ℝ) ''
        ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Icc a b)) = S ∩ Set.Icc a b := by
      ext y
      exact ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ hy, fun hy ↦ ⟨⟨y, hy.2⟩, hy, rfl⟩⟩
    rw [himg]
    exact h hx
  · intro h x hx
    have hx_cl : (⟨x, hx⟩ : ↥(Set.Icc a b)) ∈
        closure ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Icc a b)) :=
      h ⟨x, hx⟩
    rw [mem_closure_subtype_iff_image] at hx_cl
    exact closure_mono (image_preimage_subset _ _) hx_cl

/-- Metric `ε`-approximation characterization of `Icc a b ⊆ closure (S ∩ Icc a b)`. -/
theorem Icc_subset_closure_inter_iff_forall_dist_lt {S : Set ℝ} {a b : ℝ} :
    Set.Icc a b ⊆ closure (S ∩ Set.Icc a b) ↔
      ∀ x ∈ Set.Icc a b, ∀ ε > 0, ∃ y ∈ S ∩ Set.Icc a b, dist x y < ε := by
  simp only [subset_def, Metric.mem_closure_iff]

/-- Every D-connected subset `S ⊆ ℝ` containing `a` and `b` contains `[a, b]`: any omitted point
`y ∈ (a, b) \ S` induces a proper nonempty clopen located cut `S ∩ (-∞, y) = S ∩ (-∞, y]`
in `↥S`. -/
theorem IsDConnected.Icc_subset {S : Set ℝ} (hSD : IsDConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : Set.Icc a b ⊆ S := by
  intro y hy
  by_contra hyS
  have hay : a < y := lt_of_le_of_ne hy.1 fun h ↦ hyS (h ▸ ha)
  have hyb : y < b := lt_of_le_of_ne hy.2 fun h ↦ hyS (h.symm ▸ hb)
  let A : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iio y
  have hAne : A.Nonempty := ⟨⟨a, ha⟩, hay⟩
  have hAo : IsOpen A := isOpen_preimage_val isOpen_Iio
  have hAc : IsClosed A := by
    have hEq : A = (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iic y := by
      ext z
      simp only [A, mem_preimage, mem_Iio, mem_Iic]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hyS (heq ▸ z.2)⟩
    rw [hEq]
    exact isClosed_preimage_val isClosed_Iic
  have hAloc : IsLocated A := isLocated_iff_nonempty.mpr hAne
  have hAuniv : A = Set.univ := isDConnected_iff.mp hSD A hAne hAo hAc hAloc
  have hbA : (⟨b, hb⟩ : ↥S) ∈ A := hAuniv ▸ mem_univ _
  exact not_lt.mpr hyb.le (mem_preimage.mp hbA)

/-- **Lemma 1**: if `S ⊆ ℝ` is D-connected and `a, b ∈ S`, then `S ∩ [a, b]`
is dense in `[a, b]`. -/
theorem IsDConnected.Icc_subset_closure_inter {S : Set ℝ} (hSD : IsDConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b) :=
  fun _ hx ↦ subset_closure ⟨hSD.Icc_subset ha hb hx, hx⟩

/-- Subspace density formulation of Lemma . -/
theorem IsDConnected.dense_inter_Icc {S : Set ℝ} (hSD : IsDConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) :
    Dense ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Icc a b)) :=
  Icc_subset_closure_inter_iff_dense.mp (hSD.Icc_subset_closure_inter ha hb)

/-- Metric `ε`-approximation formulation of Lemma . -/
theorem IsDConnected.exists_mem_inter_Icc_dist_lt {S : Set ℝ} (hSD : IsDConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) {x : ℝ} (hx : x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S ∩ Set.Icc a b, dist x y < ε :=
  Icc_subset_closure_inter_iff_forall_dist_lt.mp (hSD.Icc_subset_closure_inter ha hb) x hx ε hε

end IntervalDensity

/-! ### Half-Line Total Boundedness and Local Total Boundedness -/

section HalfLineTotalBoundedness

/-- Constructive `ε / 3`-approximation core of **Lemma 2**: if `a ∈ S`,
`a < b`, `S ∩ [a, b]` is dense in `[a, b]`, `x ∈ [a, b]`, `r > b - a`, and `S ∩ [a - r, a + r]` is
totally bounded, then `S ∩ (-∞, x] ∩ [a - r, a + r]` is totally bounded. -/
theorem totallyBounded_inter_Iic_inter_Icc_of_dense_Icc {S : Set ℝ} {a b x r : ℝ}
    (ha : a ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hr : b - a < r)
    (htb : TotallyBounded (S ∩ Set.Icc (a - r) (a + r))) :
    TotallyBounded (S ∩ Set.Iic x ∩ Set.Icc (a - r) (a + r)) := by
  classical
  rw [totallyBounded_iff_exists_finset_approx]
  intro ε hε
  obtain ⟨F, hF_sub, hF_cov⟩ :=
    totallyBounded_iff_exists_finset_approx.mp htb (ε / 3) (by positivity)
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (a - r) (a + r) := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hξ'_exists : ∃ ξ' : ℝ,
      ξ' ∈ S ∩ Set.Iic x ∩ Set.Icc (a - r) (a + r) ∧
        (a < x → a < ξ' ∧ ξ' < x ∧ x - ξ' < ε / 3) ∧
        (¬ a < x → ξ' = a) := by
    by_cases hax : a < x
    · set δ : ℝ := min (ε / 6) ((x - a) / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      set m : ℝ := x - δ
      have hm_mem : m ∈ Set.Icc a b := by
        have hδ_le : δ ≤ (x - a) / 2 := min_le_right _ _
        refine ⟨by linarith, by linarith [hx.2]⟩
      obtain ⟨ξ', ⟨hξ'S, hξ'ab⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hdense hm_mem) δ hδ_pos
      rw [Real.dist_eq, abs_lt] at hdist
      have hδ_le_eps : δ ≤ ε / 6 := min_le_left _ _
      have hδ_le_half : δ ≤ (x - a) / 2 := min_le_right _ _
      have hξ'_gt_a : a < ξ' := by dsimp only [m] at hdist; linarith
      have hξ'_lt_x : ξ' < x := by dsimp only [m] at hdist; linarith
      have hx_sub : x - ξ' < ε / 3 := by dsimp only [m] at hdist; linarith
      exact ⟨ξ', ⟨⟨hξ'S, hξ'_lt_x.le⟩, hIcc_sub hξ'ab⟩,
        fun _ ↦ ⟨hξ'_gt_a, hξ'_lt_x, hx_sub⟩, fun h ↦ (h hax).elim⟩
    · refine ⟨a, ⟨⟨ha, hx.1⟩, hIcc_sub ⟨le_rfl, hab.le⟩⟩,
        fun h ↦ (hax h).elim, fun _ ↦ rfl⟩
  obtain ⟨ξ', hξ'_mem, hξ'_gt, hξ'_eq⟩ := hξ'_exists
  let P : Finset ℝ := F.filter (fun ξ ↦ ξ < x)
  let Q : Finset ℝ := F.filter (fun ξ ↦ x - ε / 3 < ξ)
  let Q' : Finset ℝ := if Q.Nonempty then {ξ'} else ∅
  refine ⟨P ∪ Q', ?_, fun z hz ↦ ?_⟩
  · intro u hu
    simp only [Finset.coe_union, mem_union, Finset.mem_coe, P, Q'] at hu
    rcases hu with huP | huQ'
    · have huF : u ∈ F := (Finset.mem_filter.mp huP).1
      have hux : u < x := (Finset.mem_filter.mp huP).2
      obtain ⟨huS, huI⟩ := hF_sub huF
      exact ⟨⟨huS, hux.le⟩, huI⟩
    · split_ifs at huQ' with hQ
      · simp only [Finset.mem_singleton] at huQ'
        exact huQ' ▸ hξ'_mem
      · simp at huQ'
  · have hz_big : z ∈ S ∩ Set.Icc (a - r) (a + r) := ⟨hz.1.1, hz.2⟩
    obtain ⟨ξ, hξF, hzξ⟩ := hF_cov z hz_big
    by_cases hξx : ξ < x
    · refine ⟨ξ, Finset.mem_union_left Q' (Finset.mem_filter.mpr ⟨hξF, hξx⟩), ?_⟩
      exact hzξ.trans (by linarith)
    · have hx_le_ξ : x ≤ ξ := le_of_not_gt hξx
      have hξQ : ξ ∈ Q := Finset.mem_filter.mpr ⟨hξF, by linarith⟩
      have hQ_ne : Q.Nonempty := ⟨ξ, hξQ⟩
      have hξ'_in_Q' : ξ' ∈ Q' := by simp [Q', hQ_ne]
      refine ⟨ξ', Finset.mem_union_right P hξ'_in_Q', ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hzξ_abs : |z - ξ| < ε / 3 := Real.dist_eq z ξ ▸ hzξ
      rw [abs_lt] at hzξ_abs
      have hzx : z ≤ x := hz.1.2
      have hxz : x - z < 2 * ε / 3 := by linarith
      by_cases hax : a < x
      · obtain ⟨_, hξ'_lt_x, hx_sub⟩ := hξ'_gt hax
        constructor <;> linarith
      · have heq_a : ξ' = a := hξ'_eq hax
        have hxa : x = a := le_antisymm (le_of_not_gt hax) hx.1
        rw [heq_a, ← hxa]
        constructor <;> linarith

/-- Symmetric constructive `ε / 3`-approximation core for `S ∩ [x, ∞) ∩ [b - r, b + r]`. -/
theorem totallyBounded_inter_Ici_inter_Icc_of_dense_Icc {S : Set ℝ} {a b x r : ℝ}
    (hb : b ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hr : b - a < r)
    (htb : TotallyBounded (S ∩ Set.Icc (b - r) (b + r))) :
    TotallyBounded (S ∩ Set.Ici x ∩ Set.Icc (b - r) (b + r)) := by
  let S' : Set ℝ := Neg.neg ⁻¹' S
  have hS'_b : -b ∈ S' := by simpa [S'] using hb
  have hneg_ab : -b < -a := neg_lt_neg hab
  have hdense' : Set.Icc (-b) (-a) ⊆ closure (S' ∩ Set.Icc (-b) (-a)) := by
    intro y hy
    have hmy : -y ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hcl := hdense hmy
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨w, ⟨hwS, hwab⟩, hdw⟩ := hcl ε hε
    refine ⟨-w, ⟨by simpa [S'] using hwS, by linarith [hwab.2], by linarith [hwab.1]⟩, ?_⟩
    rw [← dist_neg_neg y (-w), neg_neg]
    exact hdw
  have hx' : -x ∈ Set.Icc (-b) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hr' : -a - (-b) < r := by linarith
  have h_image_neg : ∀ T : Set ℝ, (Neg.neg '' T) = Neg.neg ⁻¹' T := fun T ↦ by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by rw [← heq, neg_neg]; exact hu, fun hy ↦ ⟨-y, hy, neg_neg y⟩⟩
  have htb' : TotallyBounded (S' ∩ Set.Icc (-b - r) (-b + r)) := by
    have hset : S' ∩ Set.Icc (-b - r) (-b + r) =
        Neg.neg '' (S ∩ Set.Icc (b - r) (b + r)) := by
      rw [h_image_neg]
      ext y
      simp only [S', mem_inter_iff, mem_preimage, mem_Icc]
      constructor <;> rintro ⟨hyS, h1, h2⟩ <;> exact ⟨hyS, by linarith, by linarith⟩
    rw [hset]
    exact htb.image isometry_neg.uniformContinuous
  have hres := totallyBounded_inter_Iic_inter_Icc_of_dense_Icc hS'_b hneg_ab hdense' hx' hr' htb'
  have htarget : S ∩ Set.Ici x ∩ Set.Icc (b - r) (b + r) =
      Neg.neg '' (S' ∩ Set.Iic (-x) ∩ Set.Icc (-b - r) (-b + r)) := by
    rw [h_image_neg]
    ext y
    simp only [S', mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, mem_Icc, neg_neg]
    constructor <;> rintro ⟨⟨hyS, hyx⟩, h1, h2⟩ <;>
      exact ⟨⟨hyS, by linarith⟩, by linarith, by linarith⟩
  rw [htarget]
  exact hres.image isometry_neg.uniformContinuous

/-- Repaired **Lemma 2 (, left cut)**: if `a ∈ S`, `a < b`, `S ∩ [a, b]` is
dense in `[a, b]`, and `x ∈ [a, b]`, then `S ∩ (-∞, x]` is locally totally bounded. -/
theorem isLocallyTotallyBounded_inter_Iic_of_dense_Icc {S : Set ℝ} {a b x : ℝ}
    (ha : a ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : IsLocallyTotallyBounded (S ∩ Set.Iic x) := by
  rw [isLocallyTotallyBounded_real_iff_Icc]
  intro c r
  let R₀ : ℝ := max (|a - c| + (b - a) + 1) (max r 0)
  have hR₀_ge_r : r ≤ R₀ := (le_max_left r 0).trans (le_max_right _ _)
  let r₁ : ℝ := R₀ + |a - c| + 1
  have hr₁_gt : b - a < r₁ := by
    have h1 : |a - c| + (b - a) + 1 ≤ R₀ := le_max_left _ _
    have h2 : 0 ≤ |a - c| := abs_nonneg _
    linarith
  have htb_ambient : TotallyBounded (S ∩ Set.Icc (a - r₁) (a + r₁)) :=
    (isLocallyTotallyBounded_real S).inter_Icc (a - r₁) (a + r₁)
  have htb_cut :=
    totallyBounded_inter_Iic_inter_Icc_of_dense_Icc ha hab hdense hx hr₁_gt htb_ambient
  refine ⟨R₀, hR₀_ge_r, htb_cut.subset ?_⟩
  intro y ⟨⟨hyS, hyx⟩, hyc⟩
  refine ⟨⟨hyS, hyx⟩, ?_⟩
  have hca : c - a ≤ |a - c| := by linarith [neg_le_abs (a - c)]
  have hac : a - c ≤ |a - c| := le_abs_self (a - c)
  exact ⟨by linarith [hyc.1], by linarith [hyc.2]⟩

/-- Repaired **Lemma 2 (, right cut)**: if `b ∈ S`, `a < b`, `S ∩ [a, b]` is
dense in `[a, b]`, and `x ∈ [a, b]`, then `S ∩ [x, ∞)` is locally totally bounded. -/
theorem isLocallyTotallyBounded_inter_Ici_of_dense_Icc {S : Set ℝ} {a b x : ℝ}
    (hb : b ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : IsLocallyTotallyBounded (S ∩ Set.Ici x) := by
  rw [isLocallyTotallyBounded_real_iff_Icc]
  intro c r
  let R₀ : ℝ := max (|b - c| + (b - a) + 1) (max r 0)
  have hR₀_ge_r : r ≤ R₀ := (le_max_left r 0).trans (le_max_right _ _)
  let r₁ : ℝ := R₀ + |b - c| + 1
  have hr₁_gt : b - a < r₁ := by
    have h1 : |b - c| + (b - a) + 1 ≤ R₀ := le_max_left _ _
    have h2 : 0 ≤ |b - c| := abs_nonneg _
    linarith
  have htb_ambient : TotallyBounded (S ∩ Set.Icc (b - r₁) (b + r₁)) :=
    (isLocallyTotallyBounded_real S).inter_Icc (b - r₁) (b + r₁)
  have htb_cut :=
    totallyBounded_inter_Ici_inter_Icc_of_dense_Icc hb hab hdense hx hr₁_gt htb_ambient
  refine ⟨R₀, hR₀_ge_r, htb_cut.subset ?_⟩
  intro y ⟨⟨hyS, hyx⟩, hyc⟩
  refine ⟨⟨hyS, hyx⟩, ?_⟩
  have hcb : c - b ≤ |b - c| := by linarith [neg_le_abs (b - c)]
  have hbc : b - c ≤ |b - c| := le_abs_self (b - c)
  exact ⟨by linarith [hyc.1], by linarith [hyc.2]⟩

/-- Combined repaired **Lemma 2**: if `a, b ∈ S` with `a < b`, `S ∩ [a, b]` is
dense in `[a, b]`, and `x ∈ [a, b]`, then both `S ∩ (-∞, x]` and `S ∩ [x, ∞)` are locally totally
bounded. -/
theorem isLocallyTotallyBounded_inter_Iic_and_Ici_of_dense_Icc {S : Set ℝ} {a b x : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    IsLocallyTotallyBounded (S ∩ Set.Iic x) ∧ IsLocallyTotallyBounded (S ∩ Set.Ici x) :=
  ⟨isLocallyTotallyBounded_inter_Iic_of_dense_Icc ha hab hdense hx,
    isLocallyTotallyBounded_inter_Ici_of_dense_Icc hb hab hdense hx⟩

/-- Locatedness consequence of Lemma  for the left half-line cut `S ∩ (-∞, x]`. -/
theorem isLocated_inter_Iic_of_dense_Icc {S : Set ℝ} {a b x : ℝ}
    (ha : a ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : IsLocated (S ∩ Set.Iic x) :=
  (isLocallyTotallyBounded_inter_Iic_of_dense_Icc ha hab hdense hx).isLocated ⟨a, ha, hx.1⟩

/-- Locatedness consequence of Lemma  for the right half-line cut `S ∩ [x, ∞)`. -/
theorem isLocated_inter_Ici_of_dense_Icc {S : Set ℝ} {a b x : ℝ}
    (hb : b ∈ S) (hab : a < b) (hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : IsLocated (S ∩ Set.Ici x) :=
  (isLocallyTotallyBounded_inter_Ici_of_dense_Icc hb hab hdense hx).isLocated ⟨b, hb, hx.2⟩

/-- If `S ∩ [a, b]` is dense in `S`, then `S ⊆ [a, b]`. -/
theorem subset_Icc_of_subset_closure_inter_Icc {S : Set ℝ} {a b : ℝ}
    (h : S ⊆ closure (S ∩ Set.Icc a b)) : S ⊆ Set.Icc a b :=
  h.trans (isClosed_Icc.closure_subset_iff.mpr inter_subset_right)

/-- Literal bounded form of Lemma : when `S ∩ [a, b]` is dense in `S`, both
`S ∩ (-∞, x]` and `S ∩ [x, ∞)` are totally bounded for every `x : ℝ`. -/
theorem totallyBounded_inter_Iic_and_Ici_of_dense_self {S : Set ℝ} {a b : ℝ} (x : ℝ)
    (h : S ⊆ closure (S ∩ Set.Icc a b)) :
    TotallyBounded (S ∩ Set.Iic x) ∧ TotallyBounded (S ∩ Set.Ici x) := by
  have hS_sub : S ⊆ Set.Icc a b := subset_Icc_of_subset_closure_inter_Icc h
  have htb : TotallyBounded (Set.Icc a b) := isCompact_Icc.totallyBounded
  exact ⟨htb.subset (inter_subset_left.trans hS_sub), htb.subset (inter_subset_left.trans hS_sub)⟩

end HalfLineTotalBoundedness

end Papers.arxiv_2606_08455
