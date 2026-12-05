module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gabriel Gutierrez Alva, Jorge Luis
   Neira Riveros, "Distance-k Domination Number in Triangular Matchstick Graphs",
   arXiv:2605.30655, https://arxiv.org/abs/2605.30655. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30655.Defs

/-!
# Generalized Distance-$k$ Domination Upper Bound for Triangular Matchstick Graphs

Formalization of Section 2 of *Distance-$k$ Domination Number in Triangular Matchstick Graphs*
(`arXiv:2605.30655`), proving the general upper bound on $\gamma_k(T_d)$ for all $k \ge 1$ and
$d = D_k q + \beta$ ($q \ge 1$, $0 \le \beta \le D_k - 1$).

## Main declarations

- `Papers.arxiv_2605_30655.standardInternalPattern`,
  `Papers.arxiv_2605_30655.card_standardInternalPattern`,
  `Papers.arxiv_2605_30655.two_mul_card_standardInternalPattern`:
  internal pattern vertex count $V_k^{\mathrm{in}} = (D_k + 5) / 2$ inside $T_{D_k}$.
- `Papers.arxiv_2605_30655.standardExternalPattern`,
  `Papers.arxiv_2605_30655.card_standardExternalPattern`,
  `Papers.arxiv_2605_30655.sharedSidePattern`,
  `Papers.arxiv_2605_30655.card_sharedSidePattern`:
  exterior pattern count $V_k^{\mathrm{ex}} = 3k$ and shared-side overlap $B_k = 2k + 2$.
- `Papers.arxiv_2605_30655.sixCopyIntersections`,
  `Papers.arxiv_2605_30655.card_sixCopyIntersections`:
  six-copy interior intersection count $I_q = (q - 1)(q - 2) / 2$.
- `Papers.arxiv_2605_30655.general_inclusion_exclusion_eq`,
  `Papers.arxiv_2605_30655.tilingDomFinset`,
  `Papers.arxiv_2605_30655.card_tilingDomFinset`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_general_upper_bound_zero`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_general_upper_bound`:
  generalized upper bound on $\gamma_k(T_{D_k q + \beta})$.

## Source correspondence

- `sections/2_generalization/lem_internal_pattern_count.tex`: `card_standardInternalPattern`.
- `sections/2_generalization/lem_external_pattern_count.tex`: `card_standardExternalPattern`,
  `card_sharedSidePattern`.
- `sections/2_generalization/lem_six_copy_intersections.tex`: `card_sixCopyIntersections`.
- `sections/intro.tex:84-94` and
  `sections/2_generalization/thm_general_upper_bound.tex`: `general_inclusion_exclusion_eq`,
  `distDomNum_triangularGridGraph_general_upper_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30655

open Combinatorics.Grid

/-! ### 1. Congruence and Bezout Helpers -/

private lemma domRadiusSize_coe (k : ℕ) :
    (domRadiusSize k : ℤ) = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 := by
  rw [domRadiusSize_def]; push_cast; ring

private lemma domRadiusSize_pos_int (k : ℕ) : (0 : ℤ) < (domRadiusSize k : ℤ) := by
  exact_mod_cast domRadiusSize_pos k

private lemma bezout_fst (k : ℕ) (z : ℤ) :
    (domRadiusSize k : ℤ) * z - (3 * (k : ℤ) + 3) * ((k : ℤ) * z) = z := by
  rw [domRadiusSize_coe]; ring

private lemma bezout_snd (k : ℕ) (z : ℤ) :
    4 * (domRadiusSize k : ℤ) * z - (6 * (k : ℤ) + 3) * ((2 * (k : ℤ) + 1) * z) = z := by
  rw [domRadiusSize_coe]; ring

private lemma bezout_diag (k : ℕ) (z : ℤ) :
    (domRadiusSize k : ℤ) * z - 3 * (k : ℤ) * (((k : ℤ) + 1) * z) = z := by
  rw [domRadiusSize_coe]; ring

private lemma dvd_of_dvd_mul_k {k : ℕ} {z : ℤ} (h : (domRadiusSize k : ℤ) ∣ (k : ℤ) * z) :
    (domRadiusSize k : ℤ) ∣ z := by
  rw [← bezout_fst k z]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

private lemma dvd_of_dvd_mul_two_k_add_one {k : ℕ} {z : ℤ}
    (h : (domRadiusSize k : ℤ) ∣ (2 * (k : ℤ) + 1) * z) :
    (domRadiusSize k : ℤ) ∣ z := by
  rw [← bezout_snd k z]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right h _)

private lemma dvd_of_dvd_mul_k_add_one {k : ℕ} {z : ℤ}
    (h : (domRadiusSize k : ℤ) ∣ ((k : ℤ) + 1) * z) :
    (domRadiusSize k : ℤ) ∣ z := by
  rw [← bezout_diag k z]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

private lemma dvd_eq_zero_of_lt {D z : ℤ} (hD : 0 < D) (hdvd : D ∣ z)
    (hlo : -D < z) (hhi : z < D) : z = 0 := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : -1 < m ∧ m < 1 := ⟨by nlinarith, by nlinarith⟩
  have hm0 : m = 0 := by omega
  simp [hm0]

private lemma dvd_eq_zero_or_eq_of_nonneg_le {D z : ℤ} (hD : 0 < D) (hdvd : D ∣ z)
    (h0 : 0 ≤ z) (hDle : z ≤ D) : z = 0 ∨ z = D := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 0 ≤ m ∧ m ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

private lemma not_dvd_of_pos_lt {D z : ℤ} (hz0 : 0 < z) (hzD : z < D) : ¬ (D ∣ z) := by
  intro h; have := dvd_eq_zero_of_lt (by omega) h (by omega) hzD; omega

private lemma emod_eq_zero_iff_mem_domPattern (k : ℕ) (p : ℤ × ℤ) :
    ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 ↔
      p ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd, Int.dvd_iff_emod_eq_zero]

private lemma existsUnique_fst_Ioc (k : ℕ) (L b : ℤ) :
    ∃! a : ℤ, a ∈ Finset.Ioc L (L + (domRadiusSize k : ℤ)) ∧ (a, b) ∈ domPattern k := by
  set D : ℤ := (domRadiusSize k : ℤ)
  have hDpos : 0 < D := domRadiusSize_pos_int k
  let a₀ : ℤ := -(3 * (k : ℤ) + 1) * b
  let a : ℤ := L + 1 + (a₀ - (L + 1)) % D
  have h0 : 0 ≤ (a₀ - (L + 1)) % D := Int.emod_nonneg _ hDpos.ne'
  have hlt : (a₀ - (L + 1)) % D < D := Int.emod_lt_of_pos _ hDpos
  have ha_Ioc : a ∈ Finset.Ioc L (L + D) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have ha_mem : (a, b) ∈ domPattern k := by
    rw [mem_domPattern_iff_dvd]
    have hdiv := Int.mul_ediv_add_emod (a₀ - (L + 1)) D
    have hsub : a - a₀ = -(D * ((a₀ - (L + 1)) / D)) := by dsimp only [a]; linarith
    have hid : (k : ℤ) * a - (2 * (k : ℤ) + 1) * b = (k : ℤ) * (a - a₀) - D * b := by
      dsimp only [a₀]
      rw [show D = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 from domRadiusSize_coe k]
      ring
    rw [hid, hsub]
    exact ⟨-((k : ℤ) * ((a₀ - (L + 1)) / D) + b), by ring⟩
  refine ⟨a, ⟨ha_Ioc, ha_mem⟩, ?_⟩
  rintro a' ⟨ha'_Ioc, ha'_mem⟩
  rw [Finset.mem_Ioc] at ha_Ioc ha'_Ioc
  have hdiff : (a' - a, 0) ∈ domPattern k := by simpa using sub_mem_domPattern ha'_mem ha_mem
  rw [mem_domPattern_iff_dvd] at hdiff
  have hdvd : D ∣ a' - a := dvd_of_dvd_mul_k (by simpa using hdiff)
  have h0' : a' - a = 0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
  omega

private lemma card_eq_of_unique_fst_Ioc (k : ℕ) (S : Finset (ℤ × ℤ)) (B : Finset ℤ)
    (L : ℤ → ℤ)
    (hiff : ∀ a b : ℤ, (a, b) ∈ S ↔
      b ∈ B ∧ a ∈ Finset.Ioc (L b) (L b + (domRadiusSize k : ℤ)) ∧ (a, b) ∈ domPattern k) :
    S.card = B.card := by
  symm
  refine Finset.card_bij
    (fun b _ ↦ (Classical.choose (existsUnique_fst_Ioc k (L b) b).exists, b)) ?_ ?_ ?_
  · intro b hb
    have hspec := Classical.choose_spec (existsUnique_fst_Ioc k (L b) b).exists
    exact (hiff _ b).mpr ⟨hb, hspec.1, hspec.2⟩
  · exact fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · rintro ⟨a, b⟩ hp
    obtain ⟨hb, ha_Ioc, ha_dom⟩ := (hiff a b).mp hp
    refine ⟨b, hb, Prod.ext ?_ rfl⟩
    exact (existsUnique_fst_Ioc k (L b) b).unique
      (Classical.choose_spec (existsUnique_fst_Ioc k (L b) b).exists) ⟨ha_Ioc, ha_dom⟩

/-! ### 2. Internal Pattern Vertex Count (`lem:internal-pattern-count`) -/

/-- Pattern vertices of `domPattern k` lying inside the standard copy of $T_{D_k}$. -/
def standardInternalPattern (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset (TriangularVertex (domRadiusSize k))).image toLat).filter
    fun p ↦ ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0

/-- Definitional unfolding of `standardInternalPattern`. -/
lemma standardInternalPattern_def (k : ℕ) :
    standardInternalPattern k =
      ((Finset.univ : Finset (TriangularVertex (domRadiusSize k))).image toLat).filter
        fun p ↦ ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 := by
  rw [standardInternalPattern]

/-- A lattice point lies in `standardInternalPattern k` iff it belongs to both the standard copy
of $T_{D_k}$ and `domPattern k`. -/
lemma mem_standardInternalPattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ standardInternalPattern k ↔
      p ∈ Set.range (@toLat (domRadiusSize k)) ∧ p ∈ domPattern k := by
  rw [standardInternalPattern_def, Finset.mem_filter, Finset.mem_image,
    emod_eq_zero_iff_mem_domPattern]
  simp [Set.mem_range]

private lemma boundary_mem_standardInternalPattern {k : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ standardInternalPattern k)
    (hb : p.2 = 0 ∨ p.1 = (domRadiusSize k : ℤ) ∨ p.1 = p.2) :
    p = (0, 0) ∨ p = ((domRadiusSize k : ℤ), 0) ∨
      p = ((domRadiusSize k : ℤ), (domRadiusSize k : ℤ)) := by
  obtain ⟨hrange, hdom⟩ := mem_standardInternalPattern.mp hp
  obtain ⟨hp0, hpb, hpa⟩ := mem_range_toLat_iff.mp hrange
  rw [mem_domPattern_iff_dvd] at hdom
  set D : ℤ := (domRadiusSize k : ℤ)
  have hDpos : 0 < D := domRadiusSize_pos_int k
  rcases hb with hb0 | haD | hab
  · have hdvd : D ∣ p.1 := dvd_of_dvd_mul_k (by simpa [hb0] using hdom)
    rcases dvd_eq_zero_or_eq_of_nonneg_le hDpos hdvd (by omega) hpa with h0 | hD
    · exact Or.inl (Prod.ext h0 hb0)
    · exact Or.inr (Or.inl (Prod.ext hD hb0))
  · have hdvd' : D ∣ (2 * (k : ℤ) + 1) * p.2 := by
      have hid : (2 * (k : ℤ) + 1) * p.2 =
          (k : ℤ) * D - ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) := by rw [haD]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_left D _) hdom
    rcases dvd_eq_zero_or_eq_of_nonneg_le hDpos (dvd_of_dvd_mul_two_k_add_one hdvd')
        hp0 (by omega) with h0 | hD
    · exact Or.inr (Or.inl (Prod.ext haD h0))
    · exact Or.inr (Or.inr (Prod.ext haD hD))
  · have hdvd' : D ∣ ((k : ℤ) + 1) * p.1 := by
      have hid : ((k : ℤ) + 1) * p.1 = -((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) := by
        rw [hab]; ring
      rw [hid]
      exact dvd_neg.mpr hdom
    rcases dvd_eq_zero_or_eq_of_nonneg_le hDpos (dvd_of_dvd_mul_k_add_one hdvd')
        (by omega) hpa with h0 | hD
    · exact Or.inl (Prod.ext h0 (by omega))
    · exact Or.inr (Or.inr (Prod.ext hD (by omega)))

private lemma existsUnique_snd_square (k : ℕ) {a : ℤ}
    (ha : a ∈ Finset.Icc 1 ((domRadiusSize k : ℤ) - 1)) :
    ∃! b : ℤ, b ∈ Finset.Icc 1 ((domRadiusSize k : ℤ) - 1) ∧ (a, b) ∈ domPattern k := by
  rw [Finset.mem_Icc] at ha
  set D : ℤ := (domRadiusSize k : ℤ)
  have hDpos : 0 < D := domRadiusSize_pos_int k
  let b₀ : ℤ := -(6 * (k : ℤ) + 3) * (k : ℤ) * a
  let b : ℤ := b₀ % D
  have hb0 : 0 ≤ b := Int.emod_nonneg _ hDpos.ne'
  have hblt : b < D := Int.emod_lt_of_pos _ hDpos
  have hb_mem : (a, b) ∈ domPattern k := by
    rw [mem_domPattern_iff_dvd]
    have hdiv := Int.mul_ediv_add_emod b₀ D
    have hsub : b₀ - b = D * (b₀ / D) := by dsimp only [b]; linarith
    have hid : (k : ℤ) * a - (2 * (k : ℤ) + 1) * b =
        ((k : ℤ) * a - (2 * (k : ℤ) + 1) * b₀) + (2 * (k : ℤ) + 1) * (b₀ - b) := by ring
    have hid2 : (k : ℤ) * a - (2 * (k : ℤ) + 1) * b₀ = 4 * (k : ℤ) * a * D := by
      dsimp only [b₀]
      rw [show D = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 from domRadiusSize_coe k]
      ring
    rw [hid, hid2, hsub]
    exact ⟨4 * (k : ℤ) * a + (2 * (k : ℤ) + 1) * (b₀ / D), by ring⟩
  have hb_ne : b ≠ 0 := by
    intro hbz
    have hdiv := hb_mem
    rw [hbz, mem_domPattern_iff_dvd] at hdiv
    exact not_dvd_of_pos_lt (D := (domRadiusSize k : ℤ)) (z := a) (by omega) (by omega)
      (dvd_of_dvd_mul_k (by simpa using hdiv))
  refine ⟨b, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb_mem⟩, ?_⟩
  rintro b' ⟨hb'_Icc, hb'_mem⟩
  rw [Finset.mem_Icc] at hb'_Icc
  have hdiff : (0, b' - b) ∈ domPattern k := by simpa using sub_mem_domPattern hb'_mem hb_mem
  rw [mem_domPattern_iff_dvd] at hdiff
  have hdvd : D ∣ b' - b := dvd_of_dvd_mul_two_k_add_one (dvd_neg.mp (by simpa using hdiff))
  have h0 : b' - b = 0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
  omega

private def squarePattern (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 ((domRadiusSize k : ℤ) - 1)) ×ˢ
    (Finset.Icc 1 ((domRadiusSize k : ℤ) - 1))).filter
    fun p ↦ ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0

private lemma mem_squarePattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ squarePattern k ↔
      p.1 ∈ Finset.Icc 1 ((domRadiusSize k : ℤ) - 1) ∧
        p.2 ∈ Finset.Icc 1 ((domRadiusSize k : ℤ) - 1) ∧ p ∈ domPattern k := by
  rw [squarePattern, Finset.mem_filter, Finset.mem_product, emod_eq_zero_iff_mem_domPattern,
    and_assoc]

private lemma card_squarePattern (k : ℕ) : (squarePattern k).card = domRadiusSize k - 1 := by
  have hbij : (Finset.Icc 1 ((domRadiusSize k : ℤ) - 1)).card = (squarePattern k).card := by
    refine Finset.card_bij
      (fun a ha ↦ (a, Classical.choose (existsUnique_snd_square k ha).exists)) ?_ ?_ ?_
    · intro a ha
      have hspec := Classical.choose_spec (existsUnique_snd_square k ha).exists
      exact mem_squarePattern.mpr ⟨ha, hspec.1, hspec.2⟩
    · exact fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb, hdom⟩ := mem_squarePattern.mp hp
      refine ⟨a, ha, Prod.ext rfl ?_⟩
      exact (existsUnique_snd_square k ha).unique
        (Classical.choose_spec (existsUnique_snd_square k ha).exists) ⟨hb, hdom⟩
  rw [← hbij, Int.card_Icc]
  have hpos := domRadiusSize_pos k
  omega

private lemma squarePattern_diag_empty {k : ℕ} {p : ℤ × ℤ} (hp : p ∈ squarePattern k) :
    p.1 ≠ p.2 := by
  intro heq
  obtain ⟨ha, -, hdom⟩ := mem_squarePattern.mp hp
  rw [Finset.mem_Icc] at ha
  rw [mem_domPattern_iff_dvd] at hdom
  have hdvd' : (domRadiusSize k : ℤ) ∣ ((k : ℤ) + 1) * p.1 := by
    have hid : ((k : ℤ) + 1) * p.1 = -((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) := by
      rw [heq]; ring
    rw [hid]
    exact dvd_neg.mpr hdom
  exact not_dvd_of_pos_lt (by omega) (by omega) (dvd_of_dvd_mul_k_add_one hdvd')

private lemma two_mul_card_squarePattern_lt (k : ℕ) :
    2 * ((squarePattern k).filter fun p ↦ p.2 < p.1).card = domRadiusSize k - 1 := by
  set S₁ := (squarePattern k).filter fun p ↦ p.2 < p.1
  set S₂ := (squarePattern k).filter fun p ↦ p.1 < p.2
  have hunion : squarePattern k = S₁ ∪ S₂ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy p.2 p.1 with h | h | h
    · exact Or.inl ⟨hp, h⟩
    · exact absurd h.symm (squarePattern_diag_empty hp)
    · exact Or.inr ⟨hp, h⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    omega
  have hcard_eq : S₁.card = S₂.card := by
    set D : ℤ := (domRadiusSize k : ℤ)
    refine Finset.card_bij (fun p _ ↦ (D - p.1, D - p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter] at hp ⊢
      obtain ⟨ha, hb, hdom⟩ := mem_squarePattern.mp hp.1
      rw [Finset.mem_Icc] at ha hb
      have hdom' : (D - p.1, D - p.2) ∈ domPattern k := by
        simpa using sub_mem_domPattern (domRadiusSize_mul_mem_domPattern k 1 1) hdom
      exact ⟨mem_squarePattern.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdom'⟩, by omega⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rw [Prod.mk.injEq] at h
      ext <;> dsimp only <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [S₁, S₂, Finset.mem_filter] at hp ⊢
      obtain ⟨ha, hb, hdom⟩ := mem_squarePattern.mp hp.1
      rw [Finset.mem_Icc] at ha hb
      have hdom' : (D - a, D - b) ∈ domPattern k := by
        simpa using sub_mem_domPattern (domRadiusSize_mul_mem_domPattern k 1 1) hdom
      refine ⟨(D - a, D - b), ⟨mem_squarePattern.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdom'⟩, by omega⟩, ?_⟩
      ext <;> dsimp only <;> omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, card_squarePattern] at hcard
  omega

/-- Twice the number of pattern vertices in the standard copy of $T_{D_k}$ equals $D_k + 5$. -/
theorem two_mul_card_standardInternalPattern (k : ℕ) :
    2 * (standardInternalPattern k).card = domRadiusSize k + 5 := by
  set D : ℤ := (domRadiusSize k : ℤ)
  have hDpos : 0 < D := domRadiusSize_pos_int k
  let corners : Finset (ℤ × ℤ) := {(0, 0), (D, 0), (D, D)}
  let interior : Finset (ℤ × ℤ) := (squarePattern k).filter fun p ↦ p.2 < p.1
  have hunion : standardInternalPattern k = corners ∪ interior := by
    ext p
    simp only [Finset.mem_union, interior, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hb : p.2 = 0 ∨ p.1 = D ∨ p.1 = p.2
      · left
        simpa only [corners, Finset.mem_insert, Finset.mem_singleton] using
          boundary_mem_standardInternalPattern hp hb
      · right
        obtain ⟨hrange, hdom⟩ := mem_standardInternalPattern.mp hp
        obtain ⟨hp0, hpb, hpa⟩ := mem_range_toLat_iff.mp hrange
        exact ⟨mem_squarePattern.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdom⟩, by omega⟩
    · rintro (hc | ⟨hsq, hlt⟩)
      · rw [mem_standardInternalPattern, mem_range_toLat_iff]
        simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨⟨le_rfl, le_rfl, hDpos.le⟩, zero_mem_domPattern k⟩
        · exact ⟨⟨le_rfl, hDpos.le, le_rfl⟩, by simpa using domRadiusSize_fst_mem_domPattern k 1⟩
        · exact ⟨⟨hDpos.le, le_rfl, le_rfl⟩,
            by simpa using domRadiusSize_mul_mem_domPattern k 1 1⟩
      · obtain ⟨ha, hb, hdom⟩ := mem_squarePattern.mp hsq
        rw [Finset.mem_Icc] at ha hb
        exact mem_standardInternalPattern.mpr
          ⟨mem_range_toLat_iff.mpr ⟨by omega, by omega, by omega⟩, hdom⟩
  have hdisj : Disjoint corners interior := by
    rw [Finset.disjoint_left]
    intro p hc hi
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [interior, Finset.mem_filter] at hi
    obtain ⟨ha, hb, -⟩ := mem_squarePattern.mp hi.1
    rw [Finset.mem_Icc] at ha hb
    rcases hc with rfl | rfl | rfl <;> simp only at ha hb <;> omega
  have hcorners : corners.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcorners, Nat.mul_add,
    two_mul_card_squarePattern_lt]
  have hDnat : 1 ≤ domRadiusSize k := domRadiusSize_pos k
  omega

/-- **Lemma `lem:internal-pattern-count`**: a standard copy of $T_{D_k}$ contains
$V_k^{\mathrm{in}} = (D_k + 5) / 2$ vertices of `domPattern k`. -/
theorem card_standardInternalPattern (k : ℕ) :
    (standardInternalPattern k).card = (domRadiusSize k + 5) / 2 := by
  have h := two_mul_card_standardInternalPattern k
  omega

/-! ### 3. External Pattern Vertex Count and Shared-Side Overlap (`lem:external-pattern-count`) -/

/-- Pattern vertices of `domPattern k` outside `standardInternalPattern k` that lie within
hexagonal distance $k$ of the standard copy of $T_{D_k}$. -/
def standardExternalPattern (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) ((domRadiusSize k : ℤ) + k)) ×ˢ
    (Finset.Icc (-(k : ℤ)) ((domRadiusSize k : ℤ) + k))).filter
    fun p ↦
      ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 ∧
        p ∉ standardInternalPattern k ∧
        ∃ u ∈ (Finset.univ : Finset (TriangularVertex (domRadiusSize k))),
          triangularDist (toLat u) p ≤ k

/-- Definitional unfolding of `standardExternalPattern`. -/
lemma standardExternalPattern_def (k : ℕ) :
    standardExternalPattern k =
      ((Finset.Icc (-(k : ℤ)) ((domRadiusSize k : ℤ) + k)) ×ˢ
        (Finset.Icc (-(k : ℤ)) ((domRadiusSize k : ℤ) + k))).filter
        fun p ↦
          ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 ∧
            p ∉ standardInternalPattern k ∧
            ∃ u ∈ (Finset.univ : Finset (TriangularVertex (domRadiusSize k))),
              triangularDist (toLat u) p ≤ k := by
  rw [standardExternalPattern]

private lemma box_bounds_of_triangularDist_toLat {d k : ℕ} {u : TriangularVertex d}
    {p : ℤ × ℤ} (hdist : triangularDist (toLat u) p ≤ k) :
    -(k : ℤ) ≤ p.1 ∧ p.1 ≤ (d : ℤ) + k ∧ -(k : ℤ) ≤ p.2 ∧ p.2 ≤ (d : ℤ) + k ∧
      -(k : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + k := by
  have hu := mem_range_toLat_iff.mp ⟨u, rfl⟩
  rw [triangularDist_def, triangularNorm_le_iff, Prod.fst_sub, Prod.snd_sub] at hdist
  omega

/-- Membership characterization of `standardExternalPattern`. -/
lemma mem_standardExternalPattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ standardExternalPattern k ↔
      p ∈ domPattern k ∧ p ∉ standardInternalPattern k ∧
        ∃ u : TriangularVertex (domRadiusSize k), triangularDist (toLat u) p ≤ k := by
  rw [standardExternalPattern_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, emod_eq_zero_iff_mem_domPattern]
  refine ⟨fun ⟨_, h⟩ ↦ let ⟨h1, h2, u, _, h3⟩ := h; ⟨h1, h2, u, h3⟩, ?_⟩
  rintro ⟨hdom, hnot, u, hdist⟩
  have hbox := box_bounds_of_triangularDist_toLat hdist
  exact ⟨⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2.1⟩⟩,
    hdom, hnot, u, Finset.mem_univ u, hdist⟩

private def extBot (k : ℕ) (j : ℤ) : ℤ × ℤ := ((3 * (k : ℤ) + 1) * j, -j)

private def extDiag (k : ℕ) (j : ℤ) : ℤ × ℤ :=
  ((domRadiusSize k : ℤ) - (3 * (k : ℤ) + 2) * j,
    (domRadiusSize k : ℤ) - (3 * (k : ℤ) + 1) * j)

private def extRight (k : ℕ) (j : ℤ) : ℤ × ℤ :=
  ((domRadiusSize k : ℤ) + j, (3 * (k : ℤ) + 2) * j)

private lemma extBot_mem_domPattern (k : ℕ) (j : ℤ) : extBot k j ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]
  exact ⟨j, by simp only [extBot]; rw [domRadiusSize_coe]; ring⟩

private lemma extDiag_mem_domPattern (k : ℕ) (j : ℤ) : extDiag k j ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]
  exact ⟨j - ((k : ℤ) + 1), by simp only [extDiag]; rw [domRadiusSize_coe]; ring⟩

private lemma extRight_mem_domPattern (k : ℕ) (j : ℤ) : extRight k j ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]
  exact ⟨(k : ℤ) - 2 * j, by simp only [extRight]; rw [domRadiusSize_coe]; ring⟩

private lemma ext_mul_bounds {k : ℕ} {j : ℤ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    3 * (k : ℤ) + 1 ≤ (3 * (k : ℤ) + 1) * j ∧
      (3 * (k : ℤ) + 1) * j ≤ (domRadiusSize k : ℤ) - 2 * (k : ℤ) - 1 ∧
      3 * (k : ℤ) + 2 ≤ (3 * (k : ℤ) + 2) * j ∧
      (3 * (k : ℤ) + 2) * j ≤ (domRadiusSize k : ℤ) - (k : ℤ) - 1 ∧
      (3 * (k : ℤ) + 2) * j - (3 * (k : ℤ) + 1) * j = j := by
  have hk1 : 1 ≤ (k : ℤ) := by omega
  have hD := domRadiusSize_coe k
  have h1 : (3 * (k : ℤ) + 1) * j ≤ (3 * (k : ℤ) + 1) * k := by nlinarith
  have h2 : (3 * (k : ℤ) + 2) * j ≤ (3 * (k : ℤ) + 2) * k := by nlinarith
  have h3 : 3 * (k : ℤ) + 1 ≤ (3 * (k : ℤ) + 1) * j := by nlinarith
  have h4 : 3 * (k : ℤ) + 2 ≤ (3 * (k : ℤ) + 2) * j := by nlinarith
  have h5 : (3 * (k : ℤ) + 1) * k = 3 * (k : ℤ) ^ 2 + k := by ring
  have h6 : (3 * (k : ℤ) + 2) * k = 3 * (k : ℤ) ^ 2 + 2 * k := by ring
  have h7 : (3 * (k : ℤ) + 2) * j - (3 * (k : ℤ) + 1) * j = j := by ring
  exact ⟨h3, by omega, h4, by omega, h7⟩

private lemma extSide_mem_standardExternalPattern {k : ℕ} {j : ℤ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    extBot k j ∈ standardExternalPattern k ∧ extDiag k j ∈ standardExternalPattern k ∧
      extRight k j ∈ standardExternalPattern k := by
  have hb := ext_mul_bounds hj1 hjk
  refine ⟨mem_standardExternalPattern.mpr ⟨extBot_mem_domPattern k j, ?_, ?_⟩,
    mem_standardExternalPattern.mpr ⟨extDiag_mem_domPattern k j, ?_, ?_⟩,
    mem_standardExternalPattern.mpr ⟨extRight_mem_domPattern k j, ?_, ?_⟩⟩
  · intro hmem
    have hrange := mem_range_toLat_iff.mp (mem_standardInternalPattern.mp hmem).1
    simp only [extBot] at hrange
    omega
  · refine ⟨⟨((3 * (k : ℤ) + 1) * j).toNat, 0, by omega⟩, ?_⟩
    rw [triangularDist_def, toLat_mk, triangularNorm_def]
    simp only [extBot, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro hmem
    have hrange := mem_range_toLat_iff.mp (mem_standardInternalPattern.mp hmem).1
    simp only [extDiag] at hrange
    omega
  · refine ⟨⟨0, ((domRadiusSize k : ℤ) - (3 * (k : ℤ) + 1) * j).toNat, by omega⟩, ?_⟩
    rw [triangularDist_def, toLat_mk, triangularNorm_def]
    simp only [extDiag, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro hmem
    have hrange := mem_range_toLat_iff.mp (mem_standardInternalPattern.mp hmem).1
    simp only [extRight] at hrange
    omega
  · refine ⟨⟨((domRadiusSize k : ℤ) - (3 * (k : ℤ) + 2) * j).toNat,
        ((3 * (k : ℤ) + 2) * j).toNat, by omega⟩, ?_⟩
    rw [triangularDist_def, toLat_mk, triangularNorm_def]
    simp only [extRight, Prod.fst_sub, Prod.snd_sub]
    omega

private lemma classify_external_box {k : ℕ} {p : ℤ × ℤ} (hdom : p ∈ domPattern k)
    (hnot : p ∉ standardInternalPattern k)
    (ha1 : -(k : ℤ) ≤ p.1) (ha2 : p.1 ≤ (domRadiusSize k : ℤ) + k)
    (hb1 : -(k : ℤ) ≤ p.2) (hab1 : -(k : ℤ) ≤ p.1 - p.2) :
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ k ∧ (p = extBot k j ∨ p = extDiag k j ∨ p = extRight k j) := by
  have hDpos : 0 < (domRadiusSize k : ℤ) := domRadiusSize_pos_int k
  have hnot_range : ¬ (0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (domRadiusSize k : ℤ)) := fun hr ↦
    hnot (mem_standardInternalPattern.mpr ⟨mem_range_toLat_iff.mpr hr, hdom⟩)
  by_cases hneg : p.2 < 0
  · let j : ℤ := -p.2
    have hj1 : 1 ≤ j := by omega
    have hjk : j ≤ k := by omega
    have hb := ext_mul_bounds hj1 hjk
    have heq : (p.1 - (3 * (k : ℤ) + 1) * j, 0) = p - extBot k j := by
      ext <;> simp only [extBot, Prod.fst_sub, Prod.snd_sub]; omega
    have hdiff : (p.1 - (3 * (k : ℤ) + 1) * j, 0) ∈ domPattern k :=
      heq ▸ sub_mem_domPattern hdom (extBot_mem_domPattern k j)
    rw [mem_domPattern_iff_dvd] at hdiff
    have hdvd := dvd_of_dvd_mul_k (by simpa using hdiff)
    have h0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
    exact ⟨j, hj1, hjk, Or.inl (Prod.ext (by dsimp only [extBot]; omega)
      (by dsimp only [extBot]; omega))⟩
  · by_cases hgt : (domRadiusSize k : ℤ) < p.1
    · let j : ℤ := p.1 - (domRadiusSize k : ℤ)
      have hj1 : 1 ≤ j := by omega
      have hjk : j ≤ k := by omega
      have hb := ext_mul_bounds hj1 hjk
      have heq : (0, p.2 - (3 * (k : ℤ) + 2) * j) = p - extRight k j := by
        ext <;> simp only [extRight, Prod.fst_sub, Prod.snd_sub]; omega
      have hdiff : (0, p.2 - (3 * (k : ℤ) + 2) * j) ∈ domPattern k :=
        heq ▸ sub_mem_domPattern hdom (extRight_mem_domPattern k j)
      rw [mem_domPattern_iff_dvd] at hdiff
      have hdvd := dvd_of_dvd_mul_two_k_add_one (dvd_neg.mp (by simpa using hdiff))
      have h0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
      exact ⟨j, hj1, hjk, Or.inr (Or.inr
        (Prod.ext (by dsimp only [extRight]; omega) (by dsimp only [extRight]; omega)))⟩
    · set j : ℤ := p.2 - p.1
      have hj1 : 1 ≤ j := by omega
      have hjk : j ≤ k := by omega
      have hb := ext_mul_bounds hj1 hjk
      let b₀ : ℤ := (domRadiusSize k : ℤ) - (3 * (k : ℤ) + 1) * j
      have heq : (p.2 - b₀, p.2 - b₀) = p - extDiag k j := by
        ext <;> simp only [extDiag, b₀, Prod.fst_sub, Prod.snd_sub]; omega
      have hdiff : (p.2 - b₀, p.2 - b₀) ∈ domPattern k :=
        heq ▸ sub_mem_domPattern hdom (extDiag_mem_domPattern k j)
      rw [mem_domPattern_iff_dvd] at hdiff
      have hdvd' : (domRadiusSize k : ℤ) ∣ ((k : ℤ) + 1) * (p.2 - b₀) := by
        have hid : ((k : ℤ) + 1) * (p.2 - b₀) =
            -((k : ℤ) * (p.2 - b₀) - (2 * (k : ℤ) + 1) * (p.2 - b₀)) := by ring
        rw [hid]
        exact dvd_neg.mpr hdiff
      have h0 := dvd_eq_zero_of_lt hDpos (dvd_of_dvd_mul_k_add_one hdvd') (by omega) (by omega)
      exact ⟨j, hj1, hjk, Or.inr (Or.inl (Prod.ext
        (by dsimp only [extDiag, b₀] at h0 ⊢; omega)
        (by dsimp only [extDiag, b₀] at h0 ⊢; omega)))⟩

private lemma standardExternalPattern_eq_union (k : ℕ) :
    standardExternalPattern k =
      ((Finset.Icc 1 (k : ℤ)).image (extBot k)) ∪
        ((Finset.Icc 1 (k : ℤ)).image (extDiag k)) ∪
        ((Finset.Icc 1 (k : ℤ)).image (extRight k)) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hp
    obtain ⟨hdom, hnot, u, hdist⟩ := mem_standardExternalPattern.mp hp
    have hbox := box_bounds_of_triangularDist_toLat hdist
    obtain ⟨j, hj1, hjk, rfl | rfl | rfl⟩ :=
      classify_external_box hdom hnot hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2.2.1
    · exact Or.inl (Or.inl ⟨j, ⟨hj1, hjk⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, ⟨hj1, hjk⟩, rfl⟩)
    · exact Or.inr ⟨j, ⟨hj1, hjk⟩, rfl⟩
  · rintro ((⟨j, ⟨hj1, hjk⟩, rfl⟩ | ⟨j, ⟨hj1, hjk⟩, rfl⟩) | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
    · exact (extSide_mem_standardExternalPattern hj1 hjk).1
    · exact (extSide_mem_standardExternalPattern hj1 hjk).2.1
    · exact (extSide_mem_standardExternalPattern hj1 hjk).2.2

/-- **Lemma `lem:external-pattern-count` (part 1)**: the number of exterior pattern vertices used
to dominate the boundary of a copy of $T_{D_k}$ is $V_k^{\mathrm{ex}} = 3k$. -/
theorem card_standardExternalPattern (k : ℕ) :
    (standardExternalPattern k).card = 3 * k := by
  set J : Finset ℤ := Finset.Icc 1 (k : ℤ)
  have hJ_card : J.card = k := by simp [J]
  have hbot : (J.image (extBot k)).card = k := by
    rw [Finset.card_image_of_injective J (fun j₁ j₂ h ↦ by
      have hy := (Prod.mk.inj h).2; omega), hJ_card]
  have hdiag : (J.image (extDiag k)).card = k := by
    rw [Finset.card_image_of_injective J (fun j₁ j₂ h ↦ by
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      have d1 : (3 * (k : ℤ) + 2) * j₁ - (3 * (k : ℤ) + 1) * j₁ = j₁ := by ring
      have d2 : (3 * (k : ℤ) + 2) * j₂ - (3 * (k : ℤ) + 1) * j₂ = j₂ := by ring
      omega), hJ_card]
  have hright : (J.image (extRight k)).card = k := by
    rw [Finset.card_image_of_injective J (fun j₁ j₂ h ↦ by
      have hx := (Prod.mk.inj h).1; omega), hJ_card]
  have hd12 : Disjoint (J.image (extBot k)) (J.image (extDiag k)) := by
    rw [Finset.disjoint_left]
    rintro _ hp1 hp2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hp2
    rw [Finset.mem_Icc] at hj₁ hj₂
    have hb := ext_mul_bounds hj₂.1 hj₂.2
    have hy := (Prod.mk.inj heq).2
    omega
  have hd12_3 : Disjoint (J.image (extBot k) ∪ J.image (extDiag k)) (J.image (extRight k)) := by
    rw [Finset.disjoint_left]
    rintro _ hp12 hp3
    obtain ⟨j₃, hj₃, rfl⟩ := Finset.mem_image.mp hp3
    rw [Finset.mem_Icc] at hj₃
    have hb3 := ext_mul_bounds hj₃.1 hj₃.2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · obtain ⟨j₁, hj₁, heq⟩ := Finset.mem_image.mp hp1
      rw [Finset.mem_Icc] at hj₁
      have hy := (Prod.mk.inj heq).2; omega
    · obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hp2
      rw [Finset.mem_Icc] at hj₂
      have hb2 := ext_mul_bounds hj₂.1 hj₂.2
      have hx := (Prod.mk.inj heq).1; omega
  rw [standardExternalPattern_eq_union, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, hbot, hdiag, hright]
  omega

/-- Pattern vertices shared by two adjacent copies of $T_{D_k}$ along their common horizontal side
$\ell_x$ (`0 ≤ a ≤ D_k` and `-k ≤ b ≤ k`). -/
def sharedSidePattern (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) (domRadiusSize k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
    fun p ↦ ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0

/-- Definitional unfolding of `sharedSidePattern`. -/
lemma sharedSidePattern_def (k : ℕ) :
    sharedSidePattern k =
      ((Finset.Icc (0 : ℤ) (domRadiusSize k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
        fun p ↦ ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 := by
  rw [sharedSidePattern]

/-- Membership characterization of `sharedSidePattern`. -/
lemma mem_sharedSidePattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ sharedSidePattern k ↔
      p ∈ domPattern k ∧ 0 ≤ p.1 ∧ p.1 ≤ (domRadiusSize k : ℤ) ∧
        -(k : ℤ) ≤ p.2 ∧ p.2 ≤ (k : ℤ) := by
  rw [sharedSidePattern_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, emod_eq_zero_iff_mem_domPattern]
  tauto

/-- `sharedSidePattern k` consists precisely of the vertices of `domPattern k` within distance
$k$ of both the standard copy $T_{D_k}$ (`0 ≤ b ≤ a ≤ D_k`) and the inverted adjacent copy
(`-D_k ≤ b ≤ 0 ∧ 0 ≤ a ∧ a - b ≤ D_k`) sharing the horizontal side $\ell_x$. -/
theorem mem_sharedSidePattern_iff_both_copies (k : ℕ) (p : ℤ × ℤ) :
    p ∈ sharedSidePattern k ↔
      p ∈ domPattern k ∧
        (∃ u : TriangularVertex (domRadiusSize k), triangularDist (toLat u) p ≤ k) ∧
        (∃ v : ℤ × ℤ, -(domRadiusSize k : ℤ) ≤ v.2 ∧ v.2 ≤ 0 ∧ 0 ≤ v.1 ∧
          v.1 - v.2 ≤ (domRadiusSize k : ℤ) ∧ triangularDist v p ≤ k) := by
  have hDpos : 0 < (domRadiusSize k : ℤ) := domRadiusSize_pos_int k
  constructor
  · intro hp
    obtain ⟨hdom, ha0, haD, hbk1, hbk2⟩ := mem_sharedSidePattern.mp hp
    refine ⟨hdom, ⟨⟨p.1.toNat, 0, by omega⟩, ?_⟩,
      ⟨(p.1, 0), by omega, le_rfl, ha0, by omega, ?_⟩⟩
    · rw [triangularDist_def, toLat_mk, triangularNorm_def]
      simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · rw [triangularDist_def, triangularNorm_def]
      simp only [Prod.fst_sub, Prod.snd_sub]; omega
  · rintro ⟨hdom, ⟨u, hu⟩, ⟨v, hv1, hv2, hv3, hv4, hv⟩⟩
    have hbox := box_bounds_of_triangularDist_toLat hu
    rw [triangularDist_def, triangularNorm_le_iff, Prod.fst_sub, Prod.snd_sub] at hv
    have hbk1 : -(k : ℤ) ≤ p.2 := hbox.2.2.1
    have hbk2 : p.2 ≤ k := by omega
    by_cases hp2 : p.2 = 0
    · have hdom' := hdom
      rw [mem_domPattern_iff_dvd, hp2] at hdom'
      have hdvd : (domRadiusSize k : ℤ) ∣ p.1 := dvd_of_dvd_mul_k (by simpa using hdom')
      have hD := domRadiusSize_coe k
      have hk_lt : (k : ℤ) < (domRadiusSize k : ℤ) := by nlinarith [sq_nonneg (k : ℤ)]
      rcases hdvd with ⟨m, hm⟩
      have hm_b : -1 < m ∧ m < 2 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
        exact mem_sharedSidePattern.mpr ⟨hdom, by omega, by omega, hbk1, hbk2⟩
    · rcases lt_or_gt_of_ne hp2 with hp2neg | hp2pos
      · set j : ℤ := -p.2
        have hb := ext_mul_bounds (k := k) (show 1 ≤ j by omega) (by omega)
        have hdiff : (p.1 - (3 * (k : ℤ) + 1) * j, 0) = p - extBot k j := by
          ext <;> simp only [extBot, Prod.fst_sub, Prod.snd_sub]; omega
        have hmem : (p.1 - (3 * (k : ℤ) + 1) * j, 0) ∈ domPattern k :=
          hdiff ▸ sub_mem_domPattern hdom (extBot_mem_domPattern k j)
        rw [mem_domPattern_iff_dvd] at hmem
        have hdvd := dvd_of_dvd_mul_k (by simpa using hmem)
        have h0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
        exact mem_sharedSidePattern.mpr ⟨hdom, by omega, by omega, hbk1, hbk2⟩
      · have hb := ext_mul_bounds (k := k) (show 1 ≤ p.2 by omega) (by omega)
        let a₁ : ℤ := (domRadiusSize k : ℤ) - (3 * (k : ℤ) + 1) * p.2
        have ha₁_dom : (a₁, p.2) ∈ domPattern k := by
          rw [mem_domPattern_iff_dvd]
          refine ⟨(k : ℤ) - p.2, ?_⟩
          dsimp only [a₁]; rw [domRadiusSize_coe]; ring
        have hdiff : (p.1 - a₁, 0) = p - (a₁, p.2) := by ext <;> simp
        have hmem : (p.1 - a₁, 0) ∈ domPattern k :=
          hdiff ▸ sub_mem_domPattern hdom ha₁_dom
        rw [mem_domPattern_iff_dvd] at hmem
        have hdvd := dvd_of_dvd_mul_k (by simpa using hmem)
        have h0 := dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega)
        exact mem_sharedSidePattern.mpr ⟨hdom, by omega, by omega, hbk1, hbk2⟩

/-- **Lemma `lem:external-pattern-count` (part 2)**: two adjacent copies of $T_{D_k}$ sharing a
side overlap in $B_k = 2k + 2$ pattern vertices. -/
theorem card_sharedSidePattern (k : ℕ) : (sharedSidePattern k).card = 2 * k + 2 := by
  set D : ℤ := (domRadiusSize k : ℤ)
  have hDpos : 0 < D := domRadiusSize_pos_int k
  set S₀ := (sharedSidePattern k).filter fun p ↦ p.2 = 0
  set S₁ := (sharedSidePattern k).filter fun p ↦ p.2 ≠ 0
  have hunion : sharedSidePattern k = S₀ ∪ S₁ := by
    ext p; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro p h0 h1
    simp only [S₀, S₁, Finset.mem_filter] at h0 h1; exact h1.2 h0.2
  have hS₀ : S₀ = {(0, 0), (D, 0)} := by
    ext p
    simp only [S₀, Finset.mem_filter, mem_sharedSidePattern, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdom, ha0, haD, -, -⟩, hb0⟩
      rw [mem_domPattern_iff_dvd, hb0] at hdom
      rcases dvd_eq_zero_or_eq_of_nonneg_le hDpos (dvd_of_dvd_mul_k (by simpa using hdom))
          ha0 haD with h0 | hD
      · exact Or.inl (Prod.ext h0 hb0)
      · exact Or.inr (Prod.ext hD hb0)
    · rintro (rfl | rfl)
      · exact ⟨⟨zero_mem_domPattern k, le_rfl, hDpos.le, by omega, by omega⟩, rfl⟩
      · exact ⟨⟨by simpa using domRadiusSize_fst_mem_domPattern k 1,
          hDpos.le, le_rfl, by omega, by omega⟩, rfl⟩
  have hS₀_card : S₀.card = 2 := by
    rw [hS₀, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hS₁_card : S₁.card = 2 * k := by
    have hiff : ∀ a b : ℤ, (a, b) ∈ S₁ ↔
        b ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 ∧
          a ∈ Finset.Ioc 0 (0 + D) ∧ (a, b) ∈ domPattern k := by
      intro a b
      simp only [S₁, Finset.mem_filter, mem_sharedSidePattern, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_Ioc, zero_add]
      constructor
      · rintro ⟨⟨hdom, ha0, haD, hb1, hb2⟩, hne⟩
        have ha_ne0 : a ≠ 0 := by
          intro ha
          rw [ha, mem_domPattern_iff_dvd] at hdom
          have hdvd := dvd_of_dvd_mul_two_k_add_one (dvd_neg.mp (by simpa using hdom))
          have hD := domRadiusSize_coe k
          have hk_sq : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith [sq_nonneg (k : ℤ)]
          exact hne (dvd_eq_zero_of_lt hDpos hdvd (by omega) (by omega))
        exact ⟨⟨hne, hb1, hb2⟩, ⟨by omega, haD⟩, hdom⟩
      · rintro ⟨⟨hne, hb1, hb2⟩, ⟨ha0, haD⟩, hdom⟩
        exact ⟨⟨hdom, ha0.le, haD, hb1, hb2⟩, hne⟩
    rw [card_eq_of_unique_fst_Ioc k S₁ ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0)
      (fun _ ↦ 0) hiff, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.card_Icc]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₀_card, hS₁_card]
  omega

/-! ### 4. Six-Copy Interior Intersections (`lem:six-copy-intersections`) -/

/-- Interior pattern vertices of the $q^2$-tiling of $T_{D_k q}$ at which six copies of
$T_{D_k}$ meet, namely $\{(D_k i, D_k j) \mid 1 \le j < i \le q - 1\}$. -/
def sixCopyIntersections (k q : ℕ) : Finset (ℤ × ℤ) :=
  (((Finset.Icc 1 (q - 1)) ×ˢ (Finset.Icc 1 (q - 1))).filter fun p ↦ p.2 < p.1).image
    fun p ↦ ((domRadiusSize k : ℤ) * (p.1 : ℤ), (domRadiusSize k : ℤ) * (p.2 : ℤ))

/-- Definitional unfolding of `sixCopyIntersections`. -/
lemma sixCopyIntersections_def (k q : ℕ) :
    sixCopyIntersections k q =
      (((Finset.Icc 1 (q - 1)) ×ˢ (Finset.Icc 1 (q - 1))).filter fun p ↦ p.2 < p.1).image
        fun p ↦ ((domRadiusSize k : ℤ) * (p.1 : ℤ), (domRadiusSize k : ℤ) * (p.2 : ℤ)) := by
  rw [sixCopyIntersections]

/-- Membership characterization of `sixCopyIntersections`. -/
lemma mem_sixCopyIntersections {k q : ℕ} {p : ℤ × ℤ} :
    p ∈ sixCopyIntersections k q ↔
      ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i ≤ q - 1 ∧
        p = ((domRadiusSize k : ℤ) * (i : ℤ), (domRadiusSize k : ℤ) * (j : ℤ)) := by
  rw [sixCopyIntersections_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hmem, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
    exact ⟨i, j, hmem.1.2.1, hmem.2, hmem.1.1.2, rfl⟩
  · rintro ⟨i, j, hj1, hji, hiq, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hiq⟩, Finset.mem_Icc.mpr ⟨hj1, by omega⟩⟩, hji⟩, rfl⟩

/-- Every six-copy intersection vertex lies in `domPattern k`. -/
lemma sixCopyIntersections_subset_domPattern (k q : ℕ) :
    ∀ p ∈ sixCopyIntersections k q, p ∈ domPattern k := by
  intro p hp
  obtain ⟨i, j, -, -, -, rfl⟩ := mem_sixCopyIntersections.mp hp
  exact domRadiusSize_mul_mem_domPattern k i j

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd

/-- **Lemma `lem:six-copy-intersections`**: the $q^2$-tiling of $T_{D_k q}$ ($q \ge 1$) has
$I_q = (q - 1)(q - 2) / 2$ interior six-copy intersection vertices. -/
theorem card_sixCopyIntersections (k q : ℕ) (hq : 1 ≤ q) :
    (sixCopyIntersections k q).card = (q - 1) * (q - 2) / 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h0 : sixCopyIntersections k 1 = ∅ := by
      ext p
      simp only [mem_sixCopyIntersections, Finset.notMem_empty, iff_false]
      rintro ⟨i, j, hj1, hji, hi0, -⟩; omega
    simp [h0]
  | succ q hq ih =>
    let newRow : Finset (ℤ × ℤ) :=
      (Finset.Icc 1 (q - 1)).image
        fun j : ℕ ↦ ((domRadiusSize k : ℤ) * (q : ℤ), (domRadiusSize k : ℤ) * (j : ℤ))
    have hunion : sixCopyIntersections k (q + 1) = sixCopyIntersections k q ∪ newRow := by
      ext p
      simp only [Finset.mem_union, mem_sixCopyIntersections, newRow, Finset.mem_image]
      constructor
      · rintro ⟨i, j, hj1, hji, hiq, rfl⟩
        by_cases hi : i = q
        · right; exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, by simp [hi]⟩
        · left; exact ⟨i, j, hj1, hji, by omega, rfl⟩
      · rintro (⟨i, j, hj1, hji, hiq, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨i, j, hj1, hji, by omega, rfl⟩
        · rw [Finset.mem_Icc] at hj
          exact ⟨q, j, hj.1, by omega, by omega, rfl⟩
    have hdisj : Disjoint (sixCopyIntersections k q) newRow := by
      rw [Finset.disjoint_left]
      intro _ hp1 hp2
      obtain ⟨i, j, -, -, hiq, rfl⟩ := mem_sixCopyIntersections.mp hp1
      obtain ⟨j', -, heq⟩ := Finset.mem_image.mp hp2
      have hx := (Prod.mk.inj heq).1
      have : (i : ℤ) = (q : ℤ) := mul_left_cancel₀ (domRadiusSize_pos_int k).ne' hx.symm
      omega
    have hnew_card : newRow.card = q - 1 := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have hy := (Prod.mk.inj h).2
        have : (j₁ : ℤ) = (j₂ : ℤ) := mul_left_cancel₀ (domRadiusSize_pos_int k).ne' hy
        omega)]
      simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hnew_card]
    have hd1 : 2 ∣ (q - 1) * (q - 2) := two_dvd_mul_pred (q - 1)
    have hd2 : 2 ∣ q * (q - 1) := two_dvd_mul_pred q
    have hstep : q * (q - 1) = (q - 1) * (q - 2) + 2 * (q - 1) := by
      rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; ring
    rw [show q + 1 - 1 = q by omega, show q + 1 - 2 = q - 1 by omega]
    omega

/-! ### 5. Generalized Upper Bound (`thm:general-upper-bound`) -/

/-- The numerator $D_k q^2 + (6k + 3)q + 2$ of the generalized upper bound is always even. -/
theorem two_dvd_general_upper_bound_num (k q : ℕ) :
    2 ∣ domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2 := by
  rcases (Nat.even_mul_succ_self k).two_dvd with ⟨a, ha⟩
  rcases (Nat.even_mul_succ_self q).two_dvd with ⟨b, hb⟩
  refine ⟨3 * a * q ^ 2 + 3 * k * q + q + 1 + b, ?_⟩
  rw [domRadiusSize_def]
  have h1 : 2 * a = k ^ 2 + k := by linarith
  have h2 : 2 * b = q ^ 2 + q := by linarith
  nlinarith

/-- Exact algebraic inclusion-exclusion identity for the $q^2$-tiling of $T_{D_k q}$ ($q \ge 1$):
$V_k q^2 - B_k \frac{3q(q-1)}{2} + I_q = \frac{D_k q^2 + (6k + 3)q + 2}{2}$. -/
theorem general_inclusion_exclusion_eq (k q : ℕ) (hq : 1 ≤ q) :
    ((domRadiusSize k + 5) / 2 + 3 * k) * q ^ 2 -
        (2 * k + 2) * (3 * q * (q - 1) / 2) + (q - 1) * (q - 2) / 2 =
      (domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2) / 2 := by
  have hD5 := two_dvd_domRadiusSize_add_five k
  have hnum := two_dvd_general_upper_bound_num k q
  rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
  · simp only [one_pow, mul_one, tsub_self, mul_zero, Nat.zero_div]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    have hq1 : 2 ∣ 3 * (m + 2) * (m + 1) := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right
        (by simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd) 3
    have hq2' : 2 ∣ (m + 1) * m := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    set V := (domRadiusSize k + 5) / 2 + 3 * k
    set E := 3 * (m + 2) * (m + 1) / 2
    set I := (m + 1) * m / 2
    set N := (domRadiusSize k * (m + 2) ^ 2 + (6 * k + 3) * (m + 2) + 2) / 2
    have h2V : 2 * V = domRadiusSize k + 6 * k + 5 := by omega
    have h2E : 2 * E = 3 * (m + 2) * (m + 1) := by omega
    have h2I : 2 * I = (m + 1) * m := by omega
    have h2N : 2 * N = domRadiusSize k * (m + 2) ^ 2 + (6 * k + 3) * (m + 2) + 2 := by omega
    have hle : (2 * k + 2) * E ≤ V * (m + 2) ^ 2 := by
      have hD : domRadiusSize k = 3 * k ^ 2 + 3 * k + 1 := domRadiusSize_def k
      nlinarith [sq_nonneg k]
    have hle2 : (2 * k + 2) * (2 * E) ≤ (2 * V) * (m + 2) ^ 2 := by nlinarith
    have halg : 2 * (V * (m + 2) ^ 2 - (2 * k + 2) * E + I) = 2 * N := by
      rw [Nat.mul_add, Nat.mul_sub_left_distrib,
        show 2 * ((2 * k + 2) * E) = (2 * k + 2) * (2 * E) by ring,
        show 2 * (V * (m + 2) ^ 2) = (2 * V) * (m + 2) ^ 2 by ring]
      zify [hle, hle2]
      zify at h2V h2E h2I h2N
      rw [h2V, h2E, h2I, h2N, domRadiusSize_def]
      push_cast; ring
    omega

/-- The covering set of vertices of `domPattern k` in the $[-k, d + k]^2$ hexagonal bounding
region around $T_d$. -/
def tilingDomFinset (k d : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) ((d : ℤ) + k)) ×ˢ
    (Finset.Icc (-(k : ℤ)) ((d : ℤ) + k))).filter
    fun p ↦ -(k : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + k ∧
      ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0

/-- Definitional unfolding of `tilingDomFinset`. -/
lemma tilingDomFinset_def (k d : ℕ) :
    tilingDomFinset k d =
      ((Finset.Icc (-(k : ℤ)) ((d : ℤ) + k)) ×ˢ
        (Finset.Icc (-(k : ℤ)) ((d : ℤ) + k))).filter
        fun p ↦ -(k : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + k ∧
          ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) % (domRadiusSize k : ℤ) = 0 := by
  rw [tilingDomFinset]

/-- Membership characterization of `tilingDomFinset`. -/
lemma mem_tilingDomFinset {k d : ℕ} {p : ℤ × ℤ} :
    p ∈ tilingDomFinset k d ↔
      p ∈ domPattern k ∧ -(k : ℤ) ≤ p.1 ∧ p.1 ≤ (d : ℤ) + k ∧
        -(k : ℤ) ≤ p.2 ∧ p.2 ≤ (d : ℤ) + k ∧
        -(k : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + k := by
  rw [tilingDomFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    emod_eq_zero_iff_mem_domPattern]
  tauto

/-- `tilingDomFinset k d` covers every vertex of $T_d$ within hexagonal distance $k$. -/
theorem tilingDomFinset_covers (k d : ℕ) :
    ∀ u : TriangularVertex d, ∃ p ∈ tilingDomFinset k d, triangularDist (toLat u) p ≤ k := by
  intro u
  obtain ⟨p, hp_dom, hp_dist⟩ := exists_mem_domPattern_triangularDist_le k (toLat u)
  exact ⟨p, mem_tilingDomFinset.mpr ⟨hp_dom, box_bounds_of_triangularDist_toLat hp_dist⟩, hp_dist⟩

private lemma tilingDomFinset_one_eq_union (k : ℕ) :
    tilingDomFinset k (domRadiusSize k) =
      standardInternalPattern k ∪ standardExternalPattern k := by
  ext p
  rw [Finset.mem_union, mem_tilingDomFinset]
  constructor
  · rintro ⟨hdom, ha1, ha2, hb1, _, hab1, _⟩
    by_cases hin : p ∈ standardInternalPattern k
    · exact Or.inl hin
    · right
      obtain ⟨j, hj1, hjk, rfl | rfl | rfl⟩ :=
        classify_external_box hdom hin ha1 ha2 hb1 hab1
      · exact (extSide_mem_standardExternalPattern hj1 hjk).1
      · exact (extSide_mem_standardExternalPattern hj1 hjk).2.1
      · exact (extSide_mem_standardExternalPattern hj1 hjk).2.2
  · rintro (hin | hex)
    · obtain ⟨hrange, hdom⟩ := mem_standardInternalPattern.mp hin
      obtain ⟨hp0, hpb, hpa⟩ := mem_range_toLat_iff.mp hrange
      exact ⟨hdom, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨hdom, -, u, hdist⟩ := mem_standardExternalPattern.mp hex
      exact ⟨hdom, box_bounds_of_triangularDist_toLat hdist⟩

private lemma card_tilingDomFinset_one (k : ℕ) :
    (tilingDomFinset k (domRadiusSize k)).card = (domRadiusSize k + 6 * k + 5) / 2 := by
  have hdisj : Disjoint (standardInternalPattern k) (standardExternalPattern k) := by
    rw [Finset.disjoint_left]
    intro p hin hex
    exact (mem_standardExternalPattern.mp hex).2.1 hin
  rw [tilingDomFinset_one_eq_union, Finset.card_union_of_disjoint hdisj,
    card_standardInternalPattern, card_standardExternalPattern]
  have hD5 := two_dvd_domRadiusSize_add_five k
  omega

private lemma card_tilingDomFinset_succ (k q : ℕ) :
    (tilingDomFinset k (domRadiusSize k * (q + 1))).card =
      (tilingDomFinset k (domRadiusSize k * q)).card +
        (domRadiusSize k * q + (domRadiusSize k + 6 * k + 3) / 2) := by
  have hDpos : 0 < (domRadiusSize k : ℤ) := domRadiusSize_pos_int k
  have hDq0 : 0 ≤ (domRadiusSize k : ℤ) * (q : ℤ) := by positivity
  have hmul_nat : domRadiusSize k * (q + 1) = domRadiusSize k * q + domRadiusSize k := by ring
  have hsub : tilingDomFinset k (domRadiusSize k * q) ⊆
      tilingDomFinset k (domRadiusSize k * (q + 1)) := by
    intro p hp
    rw [mem_tilingDomFinset] at hp ⊢
    obtain ⟨hdom, ha1, ha2, hb1, hb2, hab1, hab2⟩ := hp
    rw [hmul_nat]; push_cast
    exact ⟨hdom, ha1, by omega, hb1, by omega, hab1, by omega⟩
  set S_step := tilingDomFinset k (domRadiusSize k * (q + 1)) \
    tilingDomFinset k (domRadiusSize k * q)
  set S₁ := S_step.filter fun p ↦ p.2 < 0
  set S₂ := S_step.filter fun p ↦ 0 ≤ p.2 ∧ p.2 < (domRadiusSize k : ℤ) * q
  set S₃ := S_step.filter fun p ↦ (domRadiusSize k : ℤ) * q ≤ p.2
  have hunion : S_step = S₁ ∪ S₂ ∪ S₃ := by
    ext p; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_ge p.2 0 with h1 | h1
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · rcases lt_or_ge p.2 ((domRadiusSize k : ℤ) * q) with h2 | h2
        · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
        · exact Or.inr ⟨hp, h2⟩
    · rcases h with (h | h) | h <;> exact h.1
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  have hS₁ : S₁.card = k := by
    have hiff : ∀ a b : ℤ, (a, b) ∈ S₁ ↔
        b ∈ Finset.Icc (-(k : ℤ)) (-1) ∧
          a ∈ Finset.Ioc ((domRadiusSize k : ℤ) * q + k + b)
            ((domRadiusSize k : ℤ) * q + k + b + domRadiusSize k) ∧ (a, b) ∈ domPattern k := by
      intro a b
      simp only [S₁, S_step, Finset.mem_filter, Finset.mem_sdiff, mem_tilingDomFinset,
        Finset.mem_Icc, Finset.mem_Ioc, hmul_nat]
      push_cast
      constructor
      · rintro ⟨⟨⟨hdom, ha1, ha2, hb1, hb2, hab1, hab2⟩, hnot⟩, hb0⟩
        have hgt : (domRadiusSize k : ℤ) * q + k < a - b := by
          by_contra hle; exact hnot ⟨hdom, ha1, by omega, hb1, by omega, hab1, by omega⟩
        exact ⟨⟨hb1, by omega⟩, ⟨by omega, by omega⟩, hdom⟩
      · rintro ⟨⟨hb1, hb2⟩, ⟨ha1, ha2⟩, hdom⟩
        refine ⟨⟨⟨hdom, by omega, by omega, hb1, by omega, by omega, by omega⟩, ?_⟩, by omega⟩
        rintro ⟨-, -, -, -, -, -, hab⟩; omega
    rw [card_eq_of_unique_fst_Ioc k S₁ (Finset.Icc (-(k : ℤ)) (-1))
      (fun b ↦ (domRadiusSize k : ℤ) * q + k + b) hiff, Int.card_Icc]
    omega
  have hS₂ : S₂.card = domRadiusSize k * q := by
    have hiff : ∀ a b : ℤ, (a, b) ∈ S₂ ↔
        b ∈ Finset.Ico 0 ((domRadiusSize k : ℤ) * q) ∧
          a ∈ Finset.Ioc ((domRadiusSize k : ℤ) * q + k)
            ((domRadiusSize k : ℤ) * q + k + domRadiusSize k) ∧ (a, b) ∈ domPattern k := by
      intro a b
      simp only [S₂, S_step, Finset.mem_filter, Finset.mem_sdiff, mem_tilingDomFinset,
        Finset.mem_Ico, Finset.mem_Ioc, hmul_nat]
      push_cast
      constructor
      · rintro ⟨⟨⟨hdom, ha1, ha2, hb1, hb2, hab1, hab2⟩, hnot⟩, hb0, hbq⟩
        have hgt : (domRadiusSize k : ℤ) * q + k < a := by
          by_contra hle; exact hnot ⟨hdom, ha1, by omega, hb1, by omega, hab1, by omega⟩
        exact ⟨⟨hb0, hbq⟩, ⟨hgt, by omega⟩, hdom⟩
      · rintro ⟨⟨hb0, hbq⟩, ⟨ha1, ha2⟩, hdom⟩
        refine ⟨⟨⟨hdom, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩,
          hb0, hbq⟩
        rintro ⟨-, -, haD, -⟩; omega
    rw [card_eq_of_unique_fst_Ioc k S₂ (Finset.Ico 0 ((domRadiusSize k : ℤ) * q))
      (fun _ ↦ (domRadiusSize k : ℤ) * q + k) hiff, Int.card_Ico, sub_zero,
      ← Nat.cast_mul, Int.toNat_natCast]
  have hS₃ : S₃.card = (tilingDomFinset k (domRadiusSize k)).card - (k + 1) := by
    set baseRem := (tilingDomFinset k (domRadiusSize k)).filter fun p ↦ 0 ≤ p.2 ∧ p ≠ 0
    have hbij : S₃.card = baseRem.card := by
      let t : ℤ × ℤ := ((domRadiusSize k : ℤ) * q, (domRadiusSize k : ℤ) * q)
      have ht_mem : t ∈ domPattern k := domRadiusSize_mul_mem_domPattern k q q
      refine Finset.card_bij (fun p _ ↦ p - t) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [S₃, S_step, baseRem, Finset.mem_filter, Finset.mem_sdiff,
          mem_tilingDomFinset, hmul_nat] at hp ⊢
        obtain ⟨⟨⟨hdom, ha1, ha2, hb1, hb2, hab1, hab2⟩, hnot⟩, hqb⟩ := hp
        push_cast at ha1 ha2 hb1 hb2 hab1 hab2
        have hdom' : (a, b) - t ∈ domPattern k := sub_mem_domPattern hdom ht_mem
        have hne : (a, b) - t ≠ 0 := by
          intro hzero
          have h1 := (Prod.mk.inj hzero).1; have h2 := (Prod.mk.inj hzero).2
          dsimp only [t] at h1 h2
          exact hnot ⟨hdom, by omega, by push_cast; omega, by omega,
            by push_cast; omega, by omega, by push_cast; omega⟩
        refine ⟨⟨hdom', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hne⟩ <;>
          simp only [t, Prod.mk_sub_mk] <;> omega
      · exact fun _ _ _ _ h ↦ sub_left_inj.mp h
      · rintro ⟨a', b'⟩ hp'
        simp only [S₃, S_step, baseRem, Finset.mem_filter, Finset.mem_sdiff,
          mem_tilingDomFinset, hmul_nat] at hp' ⊢
        obtain ⟨⟨hdom', ha1', ha2', hb1', hb2', hab1', hab2'⟩, hb0', hne'⟩ := hp'
        refine ⟨(a', b') + t, ?_, add_sub_cancel_right _ _⟩
        have hdom : (a', b') + t ∈ domPattern k := add_mem_domPattern hdom' ht_mem
        have hnot : ¬ ((a', b') + t ∈ tilingDomFinset k (domRadiusSize k * q)) := by
          intro hin
          rw [mem_tilingDomFinset] at hin
          push_cast at hin
          have hnorm : triangularNorm (a', b') ≤ k := by
            rw [triangularNorm_le_iff]; dsimp only [t, Prod.mk_add_mk] at hin; omega
          have hge := two_mul_add_one_le_triangularNorm_of_mem_domPattern hdom' hne'
          omega
        refine ⟨⟨⟨hdom, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          fun h ↦ hnot (mem_tilingDomFinset.mpr h)⟩, ?_⟩ <;>
          simp only [t, Prod.mk_add_mk] <;> push_cast <;> omega
    have hsplit : tilingDomFinset k (domRadiusSize k) =
        baseRem ∪ ({(0, 0)} ∪ (tilingDomFinset k (domRadiusSize k)).filter fun p ↦ p.2 < 0) := by
      ext p
      simp only [baseRem, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hp
        by_cases hp0 : p = 0
        · exact Or.inr (Or.inl hp0)
        · by_cases hneg : p.2 < 0
          · exact Or.inr (Or.inr ⟨hp, hneg⟩)
          · exact Or.inl ⟨hp, by omega, hp0⟩
      · rintro (h | rfl | h)
        · exact h.1
        · exact mem_tilingDomFinset.mpr ⟨zero_mem_domPattern k, by omega, by omega, by omega,
            by omega, by omega, by omega⟩
        · exact h.1
    have hdisj_neg : Disjoint ({(0, 0)} : Finset (ℤ × ℤ))
        ((tilingDomFinset k (domRadiusSize k)).filter fun p ↦ p.2 < 0) := by
      rw [Finset.disjoint_left]; intro p h0 hneg
      simp only [Finset.mem_singleton, Finset.mem_filter] at h0 hneg; subst h0; omega
    have hdisj_rem : Disjoint baseRem
        ({(0, 0)} ∪ (tilingDomFinset k (domRadiusSize k)).filter fun p ↦ p.2 < 0) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [baseRem, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | hneg
      · exact h1.2.2 rfl
      · omega
    have hneg_eq : (tilingDomFinset k (domRadiusSize k)).filter (fun p ↦ p.2 < 0) =
        (Finset.Icc 1 (k : ℤ)).image (extBot k) := by
      ext p
      simp only [Finset.mem_filter, mem_tilingDomFinset, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdom, ha1, ha2, hb1, _, hab1, -⟩, hp2⟩
        have hnot : p ∉ standardInternalPattern k := fun hin ↦ by
          have hr := mem_range_toLat_iff.mp (mem_standardInternalPattern.mp hin).1; omega
        obtain ⟨j, hj1, hjk, rfl | rfl | rfl⟩ :=
          classify_external_box hdom hnot ha1 ha2 hb1 hab1
        · exact ⟨j, ⟨hj1, hjk⟩, rfl⟩
        · have hb := ext_mul_bounds hj1 hjk; dsimp only [extDiag] at hp2; omega
        · have hb := ext_mul_bounds hj1 hjk; dsimp only [extRight] at hp2; omega
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        obtain ⟨hdom, -, u, hdist⟩ :=
          mem_standardExternalPattern.mp (extSide_mem_standardExternalPattern hj1 hjk).1
        exact ⟨⟨hdom, box_bounds_of_triangularDist_toLat hdist⟩, by dsimp only [extBot]; omega⟩
    have hneg_card : ((tilingDomFinset k (domRadiusSize k)).filter fun p ↦ p.2 < 0).card = k := by
      rw [hneg_eq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have hy := (Prod.mk.inj h).2; omega), Int.card_Icc]
      omega
    have hcard_base := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj_rem, Finset.card_union_of_disjoint hdisj_neg,
      Finset.card_singleton, hneg_card] at hcard_base
    omega
  have hcard_full : S_step.card + (tilingDomFinset k (domRadiusSize k * q)).card =
      (tilingDomFinset k (domRadiusSize k * (q + 1))).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hcard_step : S_step.card = S₁.card + S₂.card + S₃.card := by
    rw [hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  rw [hS₁, hS₂, hS₃, card_tilingDomFinset_one] at hcard_step
  have hD5 : 2 ∣ domRadiusSize k + 6 * k + 5 := by
    obtain ⟨m, hm⟩ := two_dvd_domRadiusSize_add_five k
    exact ⟨m + 3 * k, by omega⟩
  have hD3 : 2 ∣ domRadiusSize k + 6 * k + 3 := by
    obtain ⟨m, hm⟩ := two_dvd_domRadiusSize_add_five k
    exact ⟨m + 3 * k - 1, by have := domRadiusSize_pos k; omega⟩
  have h2_5 := Nat.mul_div_cancel' hD5
  have h2_3 := Nat.mul_div_cancel' hD3
  have hk_le : k + 1 ≤ (domRadiusSize k + 6 * k + 5) / 2 := by
    have hD1 := domRadiusSize_pos k
    omega
  omega

/-- Exact cardinality of the tiling dominating set `tilingDomFinset k (domRadiusSize k * q)` for
all $q \ge 1$. -/
theorem card_tilingDomFinset (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (tilingDomFinset k (domRadiusSize k * q)).card =
      (domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2) / 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [mul_one, one_pow]
    rw [show domRadiusSize k + (6 * k + 3) + 2 = domRadiusSize k + 6 * k + 5 by ring]
    exact card_tilingDomFinset_one k
  | succ q hq ih =>
    rw [card_tilingDomFinset_succ, ih]
    have hD3 : 2 ∣ domRadiusSize k + 6 * k + 3 := by
      obtain ⟨m, hm⟩ := two_dvd_domRadiusSize_add_five k
      exact ⟨m + 3 * k - 1, by have := domRadiusSize_pos k; omega⟩
    have hnum := two_dvd_general_upper_bound_num k q
    have hnum' := two_dvd_general_upper_bound_num k (q + 1)
    have hid : domRadiusSize k * (q + 1) ^ 2 + (6 * k + 3) * (q + 1) + 2 =
        (domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2) +
          2 * (domRadiusSize k * q) + (domRadiusSize k + 6 * k + 3) := by ring
    omega

/-- Monotonicity of $\gamma_k(T_d)$ in the side length $d$: $d \le d'$ implies
$\gamma_k(T_d) \le \gamma_k(T_{d'})$. -/
theorem distDomNum_triangularGridGraph_mono {d d' : ℕ} (hdd' : d ≤ d') (k : ℕ) :
    (triangularGridGraph d).distDomNum k ≤ (triangularGridGraph d').distDomNum k := by
  classical
  obtain ⟨S', hS'dom, hS'card⟩ :=
    (triangularGridGraph d').exists_isDistDominatingSet_card_eq_distDomNum k
  have hcov : ∀ u : TriangularVertex d,
      ∃ p ∈ S'.image toLat, triangularDist (toLat u) p ≤ k := by
    intro u
    let u' : TriangularVertex d' := ⟨u.fst, u.snd, u.sum_le.trans hdd'⟩
    obtain ⟨w, hwS', hwedist⟩ := hS'dom u'
    refine ⟨toLat w, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hwS'), ?_⟩
    rw [triangularGridGraph_edist_eq_triangularDist] at hwedist
    exact Nat.cast_le.mp hwedist
  exact (distDomNum_triangularGridGraph_le_card_of_cover (S'.image toLat) hcov).trans
    (Finset.card_image_le.trans_eq hS'card)

/-- **Theorem `thm:general-upper-bound` ($\beta = 0$ case)**: for $k \ge 1$ and $q \ge 1$,
$\gamma_k(T_{D_k q}) \le (D_k q^2 + (6k + 3)q + 2) / 2$. -/
theorem distDomNum_triangularGridGraph_general_upper_bound_zero (k q : ℕ)
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (triangularGridGraph (domRadiusSize k * q)).distDomNum k ≤
      (domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2) / 2 := by
  have hle := distDomNum_triangularGridGraph_le_card_of_cover
    (tilingDomFinset k (domRadiusSize k * q)) (tilingDomFinset_covers k (domRadiusSize k * q))
  rwa [card_tilingDomFinset k q hk hq] at hle

/-- **Theorem `thm:general-upper-bound`**: for $k \ge 1$, $q \ge 1$, and
$0 \le \beta \le D_k - 1$, $\gamma_k(T_{D_k q + \beta})$ is bounded by
$(D_k q^2 + (6k + 3)q + 2) / 2$ if $\beta = 0$, and $(D_k (q + 1)^2 + (6k + 3)(q + 1) + 2) / 2$
if $\beta > 0$. -/
theorem distDomNum_triangularGridGraph_general_upper_bound (k q β : ℕ)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hβ : β ≤ domRadiusSize k - 1) :
    (triangularGridGraph (domRadiusSize k * q + β)).distDomNum k ≤
      if β = 0 then (domRadiusSize k * q ^ 2 + (6 * k + 3) * q + 2) / 2
      else (domRadiusSize k * (q + 1) ^ 2 + (6 * k + 3) * (q + 1) + 2) / 2 := by
  split_ifs with hβ0
  · subst hβ0
    simpa using distDomNum_triangularGridGraph_general_upper_bound_zero k q hk hq
  · have hle : domRadiusSize k * q + β ≤ domRadiusSize k * (q + 1) := by
      have hDpos := domRadiusSize_pos k
      rw [Nat.mul_add, mul_one]
      omega
    exact (distDomNum_triangularGridGraph_mono hle k).trans
      (distDomNum_triangularGridGraph_general_upper_bound_zero k (q + 1) hk (by omega))

end Papers.arxiv_2605_30655
