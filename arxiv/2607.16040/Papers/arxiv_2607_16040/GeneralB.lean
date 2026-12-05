module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.PartitionFunction
public import Papers.arxiv_2607_16040.SecondLevelProfileAndMu

import Papers.arxiv_2607_16040.SmallNData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Sector Weight Identity, Sanity Checks, and $B$-Parameter Extremal/Second-Level Theorems

This module formalizes the exact single-sector weight decomposition and $n = 4$ sanity checks of
Remark `\ref{rem:sanity}`, parts (i) and (ii) of the $B$-parameter theorem,
and the small-$n$ spectral checks of Table `\ref{tab:spectrum}` in El'mira Yu. Kalimulina, *A gap
theorem for non-trivial maximal intersecting families and an exact weighted asymptotic*
(`arXiv:2607.16040`).

## Main declarations

- **Exact sector weight formula and `rem:sanity`**: `sectorWeight_B_eq_sub`,
  `sectorWeight_four_eq`, `four_mul_sectorWeight_four_eq`, `four_mul_sectorWeight_four_le_R_four`.
- **$B$-parameter extremal classification (`thm:generalB` (i))**:
  `Lambda_B_eq_M_star_B_iff_of_five_le`, `Lambda_B_eq_M_star_B_iff_of_four`,
  `layerProfile_four_eq_of_isMLS_isKernelFree`, `Lambda_B_four_eq_of_isMLS_isKernelFree`,
  `Lambda_B_eq_M_star_B_iff_of_three`.
- **$B$-parameter second-level gap (`thm:generalB` (ii))**: `M_star_B_sub_secondGap_B_eq`,
  `Lambda_B_le_secondLevel_of_ne_oneFlipStar`, `Lambda_B_eq_secondLevel_iff_of_five_le`,
  `Lambda_B_eq_secondLevel_iff_of_six_le`,
  `no_kernelFreeMLS_Lambda_B_between_secondLevel_and_M_star_B`.
- **Small-$n$ spectrum values (`tab:spectrum`)**: `M_star_four_eq`, `M_star_five_eq`,
  `M_star_six_eq`, `secondLevel_five_eq`, `secondLevel_six_eq`.

## Source correspondence

- Section 4.3: `sectorWeight_B_eq_sub`, `sectorWeight_four_eq`,
  `four_mul_sectorWeight_four_eq`, `four_mul_sectorWeight_four_le_R_four`.
- Section 5.3 (`\label{thm:generalB}` (i)–(ii)): `Lambda_B_eq_M_star_B_iff_of_five_le`,
  `Lambda_B_eq_M_star_B_iff_of_four`, `layerProfile_four_eq_of_isMLS_isKernelFree`,
  `Lambda_B_four_eq_of_isMLS_isKernelFree`, `Lambda_B_eq_M_star_B_iff_of_three`,
  `M_star_B_sub_secondGap_B_eq`, `Lambda_B_le_secondLevel_of_ne_oneFlipStar`,
  `Lambda_B_eq_secondLevel_iff_of_five_le`, `Lambda_B_eq_secondLevel_iff_of_six_le`,
  `no_kernelFreeMLS_Lambda_B_between_secondLevel_and_M_star_B`.
- Appendix B: `M_star_four_eq`, `M_star_five_eq`, `M_star_six_eq`,
  `secondLevel_five_eq`, `secondLevel_six_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. Exact Single-Sector Weight Formula and `rem:sanity` -/

section SectorExactAndSanity

private lemma sum_powerset_insert_mem_B {n B : ℕ} (hB : 1 ≤ B) {A : Finset (Fin n)}
    {U : Finset (Finset (Fin n))} (hA : A ∉ U) :
    ∑ ℱ ∈ (insert A U).powerset.filter (A ∈ ·), ∏ S ∈ ℱ, w_B n B S =
      w_B n B A * B ^ Lambda_B n B U := by
  classical
  have hbij :
      ∑ ℱ ∈ (insert A U).powerset.filter (A ∈ ·), ∏ S ∈ ℱ, w_B n B S =
        ∑ 𝒢 ∈ U.powerset, w_B n B A * ∏ S ∈ 𝒢, w_B n B S := by
    refine Finset.sum_bij (fun ℱ _ ↦ ℱ.erase A) ?_ ?_ ?_ ?_
    · intro ℱ hℱ
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ).1
      rw [Finset.mem_powerset]
      intro S hS
      have hSe := Finset.mem_erase.mp hS
      rcases Finset.mem_insert.mp (hsub hSe.2) with hSA | hSU
      · exact absurd hSA hSe.1
      · exact hSU
    · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ hEq
      have hA₁ : A ∈ ℱ₁ := (Finset.mem_filter.mp hℱ₁).2
      have hA₂ : A ∈ ℱ₂ := (Finset.mem_filter.mp hℱ₂).2
      rw [← Finset.insert_erase hA₁, ← Finset.insert_erase hA₂, hEq]
    · intro 𝒢 h𝒢
      have hsub := Finset.mem_powerset.mp h𝒢
      have hAG : A ∉ 𝒢 := fun h ↦ hA (hsub h)
      refine ⟨insert A 𝒢, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_insert A hsub), Finset.mem_insert_self A 𝒢⟩,
        Finset.erase_insert hAG⟩
    · intro ℱ hℱ
      exact (Finset.mul_prod_erase ℱ (w_B n B) (Finset.mem_filter.mp hℱ).2).symm
  rw [hbij, ← Finset.mul_sum, sum_powerset_prod_w_B_eq_pow_Lambda_B hB]

private lemma sum_powerset_oneFlipStar_mem_compl_B {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B)
    (a : Fin n) :
    ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (({a}ᶜ : Finset (Fin n)) ∈ ·),
        ∏ S ∈ ℱ, w_B n B S =
      (B ^ B - 1) * B ^ (M_star_B n B - B) := by
  let A : Finset (Fin n) := {a}ᶜ
  have hA_mem : A ∈ oneFlipStar n a := mem_oneFlipStar_iff.mpr (Or.inl rfl)
  rw [← Finset.insert_erase hA_mem, sum_powerset_insert_mem_B hB (Finset.notMem_erase _ _)]
  have hlam_add : B ^ (n - #A) + Lambda_B n B ((oneFlipStar n a).erase A) = M_star_B n B := by
    have h := Lambda_B_insert n B (S := A) (ℱ := (oneFlipStar n a).erase A)
      (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hA_mem, Lambda_B_oneFlipStar hn a] at h
    exact h.symm
  have hcardA : n - #A = 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  rw [hcardA, pow_one] at hlam_add
  have hlam_eq : Lambda_B n B ((oneFlipStar n a).erase A) = M_star_B n B - B := by omega
  rw [w_B_def, hcardA, pow_one, hlam_eq]

private lemma mem_compl_singleton_of_subset_oneFlipStar_kf {n : ℕ} {a : Fin n}
    {ℱ : Finset (Finset (Fin n))} (hsub : ℱ ⊆ oneFlipStar n a) (hkf : IsKernelFree n ℱ) :
    ({a}ᶜ : Finset (Fin n)) ∈ ℱ := by
  by_contra hnot
  apply hkf
  refine isKernelBearing_iff.mpr ⟨a, fun S hS ↦ ?_⟩
  rcases mem_oneFlipStar_iff.mp (hsub hS) with rfl | ⟨haS, _⟩
  · exact absurd hS hnot
  · exact haS

private def liftSuccAbove {m : ℕ} (a : Fin (m + 1)) (T : Finset (Fin m)) :
    Finset (Fin (m + 1)) :=
  insert a (T.image a.succAbove)

private def projSuccAbove {m : ℕ} (a : Fin (m + 1)) (S : Finset (Fin (m + 1))) :
    Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m ↦ a.succAbove x ∈ S

private lemma projSuccAbove_liftSuccAbove {m : ℕ} (a : Fin (m + 1)) (T : Finset (Fin m)) :
    projSuccAbove a (liftSuccAbove a T) = T := by
  ext x
  simp only [projSuccAbove, liftSuccAbove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image, Fin.succAbove_ne, false_or]
  exact ⟨fun ⟨y, hyT, hEq⟩ ↦ Fin.succAbove_right_injective hEq ▸ hyT, fun hxT ↦ ⟨x, hxT, rfl⟩⟩

private lemma liftSuccAbove_projSuccAbove {m : ℕ} {a : Fin (m + 1)} {S : Finset (Fin (m + 1))}
    (haS : a ∈ S) : liftSuccAbove a (projSuccAbove a S) = S := by
  ext y
  simp only [liftSuccAbove, projSuccAbove, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨x, hxS, rfl⟩)
    · exact haS
    · exact hxS
  · intro hyS
    by_cases hya : y = a
    · exact Or.inl hya
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hya
      exact Or.inr ⟨x, hyS, rfl⟩

private lemma card_liftSuccAbove {m : ℕ} (a : Fin (m + 1)) (T : Finset (Fin m)) :
    #(liftSuccAbove a T) = #T + 1 := by
  rw [liftSuccAbove, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  simp [Fin.succAbove_ne]

/-- Exact inclusion--exclusion identity for the single-sector kernel-free weight $S_B(n, a)$:
$S_B(n, a) = (B^B - 1)\bigl(B^{M_n^*(B) - B} - Z_\cap^{(B)}(n - 1)\bigr)$ for $2 \le n$ and
$1 \le B$. -/
theorem sectorWeight_B_eq_sub {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B) (a : Fin n) :
    (sectorWeight_B n B a : ℤ) =
      ((B ^ B - 1 : ℕ) : ℤ) * ((B : ℤ) ^ (M_star_B n B - B) - (Z_cap_B (n - 1) B : ℤ)) := by
  classical
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hm1 : 1 ≤ m := by omega
    let A : Finset (Fin (m + 1)) := {a}ᶜ
    let P_A := (oneFlipStar (m + 1) a).powerset.filter (A ∈ ·)
    have hpart := Finset.sum_filter_add_sum_filter_not (s := P_A) (p := IsKernelFree (m + 1))
      (f := fun ℱ ↦ ∏ S ∈ ℱ, w_B (m + 1) B S)
    have hkf_eq : P_A.filter (IsKernelFree (m + 1)) =
        (oneFlipStar (m + 1) a).powerset.filter (IsKernelFree (m + 1)) := by
      ext ℱ; simp only [P_A, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1,
        mem_compl_singleton_of_subset_oneFlipStar_kf h1 h3⟩, h3⟩⟩
    have hbad_eq : ∑ ℱ ∈ P_A.filter (fun ℱ ↦ ¬ IsKernelFree (m + 1) ℱ),
          ∏ S ∈ ℱ, w_B (m + 1) B S =
        (B ^ B - 1) * Z_cap_B m B := by
      rw [Z_cap_B_def, Finset.mul_sum]
      refine Finset.sum_bij (fun ℱ _ ↦ (ℱ.erase A).image (projSuccAbove a)) ?_ ?_ ?_ ?_
      · intro ℱ hℱ
        have hm := Finset.mem_filter.mp hℱ
        have hPA := Finset.mem_filter.mp hm.1
        have hsub := Finset.mem_powerset.mp hPA.1
        obtain ⟨j, hj⟩ := isKernelBearing_iff.mp (by simpa [isKernelFree_def] using hm.2)
        have hja : j ≠ a := fun hja_eq ↦
          Finset.mem_compl.mp (hj A hPA.2) (Finset.mem_singleton.mpr hja_eq)
        obtain ⟨x₀, rfl⟩ := Fin.exists_succAbove_eq hja
        have hkb : IsKernelBearing m ((ℱ.erase A).image (projSuccAbove a)) := by
          refine isKernelBearing_iff.mpr ⟨x₀, fun T hT ↦ ?_⟩
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
          simp only [projSuccAbove, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj S (Finset.mem_of_mem_erase hS)
        refine Finset.mem_filter.mpr ⟨mem_intFam_iff.mpr ⟨?_, fun T₁ hT₁ T₂ hT₂ hd ↦ ?_⟩, hkb⟩
        · intro hE
          obtain ⟨S, hS, hproj⟩ := Finset.mem_image.mp hE
          have hSe := Finset.mem_erase.mp hS
          rcases mem_oneFlipStar_iff.mp (hsub hSe.2) with hSA | ⟨haS, hS_ne⟩
          · exact hSe.1 hSA
          · have hlift := liftSuccAbove_projSuccAbove haS
            rw [hproj] at hlift
            simp [liftSuccAbove] at hlift
            exact hS_ne hlift.symm
        · obtain ⟨x, hx⟩ := isKernelBearing_iff.mp hkb
          exact Finset.disjoint_left.mp hd
            (hx T₁ (Finset.mem_coe.mp hT₁)) (hx T₂ (Finset.mem_coe.mp hT₂))
      · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ hEq
        have hA₁ : A ∈ ℱ₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hℱ₁).1).2
        have hA₂ : A ∈ ℱ₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hℱ₂).1).2
        have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hℱ₁).1).1
        have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hℱ₂).1).1
        have hrec : ∀ {ℱ : Finset (Finset (Fin (m + 1)))}, ℱ ⊆ oneFlipStar (m + 1) a →
            A ∈ ℱ → insert A (((ℱ.erase A).image (projSuccAbove a)).image (liftSuccAbove a)) = ℱ :=
          fun {ℱ} hsub hA ↦ by
            have her : ((ℱ.erase A).image (projSuccAbove a)).image (liftSuccAbove a) =
                ℱ.erase A := by
              rw [Finset.image_image]
              refine (Finset.image_congr fun S hS ↦ ?_).trans Finset.image_id
              have hSe := Finset.mem_erase.mp (Finset.mem_coe.mp hS)
              rcases mem_oneFlipStar_iff.mp (hsub hSe.2) with hSA | ⟨haS, _⟩
              · exact absurd hSA hSe.1
              · exact liftSuccAbove_projSuccAbove haS
            rw [her, Finset.insert_erase hA]
        rw [← hrec hsub₁ hA₁, ← hrec hsub₂ hA₂, hEq]
      · intro ℋ hℋ
        obtain ⟨hℋ_int, hkb⟩ := Finset.mem_filter.mp hℋ
        obtain ⟨x₀, hx₀⟩ := isKernelBearing_iff.mp hkb
        let ℱ : Finset (Finset (Fin (m + 1))) := insert A (ℋ.image (liftSuccAbove a))
        have hA_not : A ∉ ℋ.image (liftSuccAbove a) := by
          intro hmem
          obtain ⟨T, _, hEq⟩ := Finset.mem_image.mp hmem
          have ha_in : a ∈ A := hEq ▸ Finset.mem_insert_self a _
          simp [A] at ha_in
        have hℱ_sub : ℱ ⊆ oneFlipStar (m + 1) a := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hmem
          · exact mem_oneFlipStar_iff.mpr (Or.inl rfl)
          · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hmem
            refine mem_oneFlipStar_iff.mpr (Or.inr ⟨Finset.mem_insert_self a _, fun hsing ↦ ?_⟩)
            have hc := congrArg Finset.card hsing
            rw [card_liftSuccAbove, Finset.card_singleton] at hc
            have hT_pos : 0 < #T := Finset.card_pos.mpr
              (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ (mem_intFam_iff.mp hℋ_int).1 (hE ▸ hT))
            omega
        have hℱ_kb : IsKernelBearing (m + 1) ℱ := by
          refine isKernelBearing_iff.mpr ⟨a.succAbove x₀, fun S hS ↦ ?_⟩
          rcases Finset.mem_insert.mp hS with rfl | hmem
          · exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne a x₀))
          · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hmem
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx₀ T hT))
        refine ⟨ℱ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hℱ_sub,
          Finset.mem_insert_self A _⟩, by simpa [isKernelFree_def] using hℱ_kb⟩, ?_⟩
        dsimp only [ℱ]
        rw [Finset.erase_insert hA_not, Finset.image_image]
        simp [Function.comp_def, projSuccAbove_liftSuccAbove]
      · intro ℱ hℱ
        have hPA := Finset.mem_filter.mp (Finset.mem_filter.mp hℱ).1
        have hsub := Finset.mem_powerset.mp hPA.1
        rw [← Finset.mul_prod_erase ℱ (w_B (m + 1) B) hPA.2]
        have hwA : w_B (m + 1) B A = B ^ B - 1 := by
          rw [w_B_def, show m + 1 - #A = 1 by
            rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega, pow_one]
        rw [hwA]
        congr 1
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun S hS ↦ ?_
          have hSe := Finset.mem_erase.mp hS
          rcases mem_oneFlipStar_iff.mp (hsub hSe.2) with hSA | ⟨haS, _⟩
          · exact absurd hSA hSe.1
          · have hc := congrArg Finset.card (liftSuccAbove_projSuccAbove haS)
            rw [card_liftSuccAbove] at hc
            rw [w_B_def, w_B_def, show m + 1 - #S = m - #(projSuccAbove a S) by omega]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∈ S₁ := by
            rcases mem_oneFlipStar_iff.mp (hsub (Finset.mem_of_mem_erase hS₁)) with h | ⟨ha, _⟩
            · exact absurd h (Finset.mem_erase.mp hS₁).1
            · exact ha
          have ha₂ : a ∈ S₂ := by
            rcases mem_oneFlipStar_iff.mp (hsub (Finset.mem_of_mem_erase hS₂)) with h | ⟨ha, _⟩
            · exact absurd h (Finset.mem_erase.mp hS₂).1
            · exact ha
          rw [← liftSuccAbove_projSuccAbove ha₁, ← liftSuccAbove_projSuccAbove ha₂, hEq]
    rw [hkf_eq, ← sectorWeight_B_def, hbad_eq,
      sum_powerset_oneFlipStar_mem_compl_B (by omega) hB a] at hpart
    have hnat : (B ^ B - 1) * B ^ (M_star_B (m + 1) B - B) =
        sectorWeight_B (m + 1) B a + (B ^ B - 1) * Z_cap_B m B := hpart.symm
    have hz : (((B ^ B - 1) * B ^ (M_star_B (m + 1) B - B) : ℕ) : ℤ) =
        ((sectorWeight_B (m + 1) B a + (B ^ B - 1) * Z_cap_B m B : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hz
    have hsub_eq : m + 1 - 1 = m := by omega
    rw [hsub_eq]
    linarith

/-- Binary single-sector lower bound in the display form of Proposition `\ref{prop:one-sector}`:
$\Sigma_a \ge \frac{3}{4} \cdot 2^{M_n^*}
  \bigl(1 - (n - 1) 2^{-(2 \cdot 3^{n - 2} - 2^{n - 1})}\bigr)$
for $3 \le n$. -/
theorem sectorWeight_ge_paper {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ (M_star n) *
        (1 - ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 * 3 ^ (n - 2) - 2 ^ (n - 1) : ℕ) : ℤ))) ≤
      (sectorWeight n a : ℝ) := by
  have hexp : 2 * 3 ^ (n - 2) - 2 ^ (n - 1) = 2 * (3 ^ (n - 2) - 2 ^ (n - 2)) := by
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    rw [hpow, Nat.mul_sub_left_distrib]
  rw [hexp]
  exact sectorWeight_ge hn a

/-- Binary Bonferroni lower bound in the display form of Proposition `\ref{prop:n-sector}`:
$R(n) \ge \sum_{a \in [n]} \Sigma_a - \binom{n}{2} 2^{3^{n - 2} + 4}$ for $3 \le n$. -/
theorem R_ge_sum_sectorWeight_sub {n : ℕ} (hn : 3 ≤ n) :
    (∑ a : Fin n, (sectorWeight n a : ℤ)) -
        (n.choose 2 : ℤ) * (2 : ℤ) ^ (3 ^ (n - 2) + 4) ≤ (R n : ℤ) := by
  simpa [sectorWeight_def, R_def] using R_B_ge_sum_sectorWeight_B_sub (B := 2) hn

/-- Numerical sanity check: at $n = 4$, $S(4, a) = 1\,568\,322$ for every
$a \in [4]$. -/
theorem sectorWeight_four_eq (a : Fin 4) : sectorWeight 4 a = 1568322 := by
  have hz := sectorWeight_B_eq_sub (n := 4) (B := 2) (by decide) (by decide) a
  rw [← sectorWeight_def, ← Z_cap_def, Z_cap_three_eq, M_star_B_def] at hz
  norm_num at hz
  omega

/-- Numerical sanity check: at $n = 4$, $\sum_{a \in [4]} S(4, a) =
4 \cdot 1\,568\,322 = 6\,273\,288$. -/
theorem four_mul_sectorWeight_four_eq (a : Fin 4) : 4 * sectorWeight 4 a = 6273288 := by
  rw [sectorWeight_four_eq a]

/-- Numerical sanity check: at $n = 4$, $4 S(4, a) = 6\,273\,288 \le
13\,158\,882 = R(4)$. -/
theorem four_mul_sectorWeight_four_le_R_four (a : Fin 4) : 4 * sectorWeight 4 a ≤ R 4 := by
  rw [four_mul_sectorWeight_four_eq a, R_four_eq]; decide

end SectorExactAndSanity

/-! ### 2. $B$-Parameter Extremal and Second-Level Theorems (`\label{thm:generalB}` (i)–(ii)) -/

section GeneralBLevelOneAndTwo

private lemma M_star_B_eq_Lambda_Q_rhs (n B : ℕ) :
    M_star_B n B = (B + 1) ^ (n - 1) - (B + 1 - 1) ^ (n - 1) + (B + 1 - 1) := by
  rw [M_star_B_def]; simp only [Nat.add_sub_cancel]

/-- $B$-parameter extremal classification for $5 \le n$ and $2 \le B$ (`\label{thm:generalB}` (i)):
$\Lambda_B(\mathcal{F}) = M_n^*(B)$ iff $\mathcal{F} = \mathcal{F}_a^*$ for some $a \in [n]$. -/
theorem Lambda_B_eq_M_star_B_iff_of_five_le {n B : ℕ} (hn : 5 ≤ n) (hB : 2 ≤ B)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda_B n B ℱ = M_star_B n B ↔ ∃ a : Fin n, ℱ = oneFlipStar n a := by
  rw [Lambda_B_eq_Lambda_Q, M_star_B_eq_Lambda_Q_rhs]
  exact Lambda_Q_eq_iff_of_five_le hn (by omega : 3 ≤ B + 1) hℱ hkf

/-- $B$-parameter extremal classification for $n = 4$ and $2 \le B$ (`\label{thm:generalB}` (i)):
$\Lambda_B(\mathcal{F}) = M_4^*(B)$ iff $\mathcal{F}$ is one of the $4$ one-flip stars or $4$
triangle systems. -/
theorem Lambda_B_eq_M_star_B_iff_of_four {B : ℕ} (hB : 2 ≤ B)
    {ℱ : Finset (Finset (Fin 4))} (hℱ : ℱ ∈ intFam 4) (hkf : IsKernelFree 4 ℱ) :
    Lambda_B 4 B ℱ = M_star_B 4 B ↔
      (∃ a : Fin 4, ℱ = oneFlipStar 4 a) ∨
        (∃ T : Finset (Fin 4), #T = 3 ∧ ℱ = triangleSystem T) := by
  rw [Lambda_B_eq_Lambda_Q, M_star_B_eq_Lambda_Q_rhs]
  exact Lambda_Q_eq_iff_of_four (by omega : 3 ≤ B + 1) hℱ hkf

/-- Layer profile of every kernel-free MLS on `Fin 4` (`\label{thm:generalB}` (i)):
$(f_0, f_1, f_2, f_3, f_4) = (0, 0, 3, 4, 1)$. -/
theorem layerProfile_four_eq_of_isMLS_isKernelFree {M : Finset (Finset (Fin 4))}
    (hM : IsMLS 4 M) (hkf : IsKernelFree 4 M) :
    (layerCount 4 0 M, layerCount 4 1 M, layerCount 4 2 M,
      layerCount 4 3 M, layerCount 4 4 M) = (0, 0, 3, 4, 1) := by
  have hf0 := layerCount_zero_of_mem_intFam hM.mem_intFam
  have hf1 := layerCount_one_of_isMLS_isKernelFree hM hkf
  have hf4 := layerCount_univ_of_isMLS (n := 4) (by decide) hM
  have hc13 := layerCount_add_compl_of_isMLS (n := 4) (k := 1) (by decide) (by decide) hM
  have hc22 := layerCount_add_compl_of_isMLS_of_le (n := 4) (k := 2) (by decide) (by decide) hM
  rw [show 4 - 1 = 3 by decide, Nat.choose_one_right] at hc13
  rw [show 4 - 2 = 2 by decide, show (4 : ℕ).choose 2 = 6 by decide] at hc22
  simp [hf0, hf1, hf4, show layerCount 4 3 M = 4 by omega, show layerCount 4 2 M = 3 by omega]

/-- Exact $B$-exponent of every kernel-free MLS on `Fin 4` (`\label{thm:generalB}` (i)):
$\Lambda_B(M) = 3 B^2 + 4 B + 1 = M_4^*(B)$. -/
theorem Lambda_B_four_eq_of_isMLS_isKernelFree (B : ℕ) {M : Finset (Finset (Fin 4))}
    (hM : IsMLS 4 M) (hkf : IsKernelFree 4 M) :
    Lambda_B 4 B M = 3 * B ^ 2 + 4 * B + 1 ∧ 3 * B ^ 2 + 4 * B + 1 = M_star_B 4 B := by
  have hprof := layerProfile_four_eq_of_isMLS_isKernelFree hM hkf
  have hf0 : layerCount 4 0 M = 0 := congrArg (fun t ↦ t.1) hprof
  have hf1 : layerCount 4 1 M = 0 := congrArg (fun t ↦ t.2.1) hprof
  have hf2 : layerCount 4 2 M = 3 := congrArg (fun t ↦ t.2.2.1) hprof
  have hf3 : layerCount 4 3 M = 4 := congrArg (fun t ↦ t.2.2.2.1) hprof
  have hf4 : layerCount 4 4 M = 1 := congrArg (fun t ↦ t.2.2.2.2) hprof
  have hmaps : ∀ S ∈ M, #S ∈ Finset.range 5 := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  have hL : Lambda_B 4 B M = ∑ k ∈ Finset.range 5, layerCount 4 k M * B ^ (4 - k) := by
    rw [Lambda_B_def, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
      Finset.sum_const, smul_eq_mul, layerCount_def]
  rw [hL, show Finset.range 5 = {0, 1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hf0, hf1, hf2, hf3, hf4]
  refine ⟨by norm_num; ring, ?_⟩
  rw [M_star_B_def, show 4 - 1 = 3 by decide]
  have hle : B ^ 3 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ B) 3
  zify [hle]; ring

/-- $B$-parameter extremal classification for $n = 3$ and $2 \le B$ (`\label{thm:generalB}` (i)):
$\Lambda_B(\mathcal{F}) = M_3^*(B)$ iff $\mathcal{F} = \mathcal{F}_a^*$. -/
theorem Lambda_B_eq_M_star_B_iff_of_three {B : ℕ} (hB : 2 ≤ B)
    {ℱ : Finset (Finset (Fin 3))} (hℱ : ℱ ∈ intFam 3) (hkf : IsKernelFree 3 ℱ) :
    Lambda_B 3 B ℱ = M_star_B 3 B ↔ ∃ a : Fin 3, ℱ = oneFlipStar 3 a := by
  rw [Lambda_B_eq_Lambda_Q, M_star_B_eq_Lambda_Q_rhs]
  exact (Lambda_Q_eq_iff_of_three (by omega : 3 ≤ B + 1) hℱ hkf).trans
    ⟨fun h ↦ ⟨0, h.trans (oneFlipStar_three_eq_akBall 0).symm⟩,
      fun ⟨a, ha⟩ ↦ ha.trans (oneFlipStar_three_eq_akBall a)⟩

/-- Closed form for the $B$-parameter second-level value
$M_n^*(B) - (B^{n - 2} - B^2) = (B + 1)^{n - 1} - (B + 1) B^{n - 2} + B(B + 1)$
for $4 \le n$ and $1 \le B$. -/
theorem M_star_B_sub_secondGap_B_eq {n B : ℕ} (hn : 4 ≤ n) (hB : 1 ≤ B) :
    M_star_B n B - (B ^ (n - 2) - B ^ 2) =
      (B + 1) ^ (n - 1) - (B + 1) * B ^ (n - 2) + B * (B + 1) := by
  have hB2_le : B ^ 2 ≤ B ^ (n - 2) := Nat.pow_le_pow_right hB (by omega)
  have hB1_le : B ^ (n - 1) ≤ (B + 1) ^ (n - 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
  have hB2_1_le : (B + 1) * B ^ (n - 2) ≤ (B + 1) ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left (B + 1) (Nat.pow_le_pow_left (Nat.le_succ B) _)
  have hgap_le : B ^ (n - 2) - B ^ 2 ≤ M_star_B n B := by
    rw [M_star_B_def, show n - 1 = (n - 2) + 1 by omega,
      pow_succ' (B + 1) (n - 2), pow_succ' B (n - 2), add_mul, one_mul]
    have h1 : B ^ (n - 2) ≤ (B + 1) ^ (n - 2) := Nat.pow_le_pow_left (Nat.le_succ B) _
    have h2 : B * B ^ (n - 2) ≤ B * (B + 1) ^ (n - 2) := Nat.mul_le_mul_left B h1
    omega
  rw [M_star_B_def] at hgap_le ⊢
  zify [hgap_le, hB2_le, hB1_le, hB2_1_le]
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ' ((B : ℤ) + 1) (n - 2), pow_succ' (B : ℤ) (n - 2)]
  ring

private lemma cast_pow_mul_mu_p_secondLevel {n B : ℕ} (hn : 4 ≤ n) (hB : 1 ≤ B) :
    ((B + 1 : ℕ) : ℝ) ^ n *
        ((1 / ((B + 1 : ℕ) : ℝ)) -
          (1 / ((B + 1 : ℕ) : ℝ)) * (1 - 1 / ((B + 1 : ℕ) : ℝ)) ^ (n - 2) +
          (1 - 1 / ((B + 1 : ℕ) : ℝ)) * (1 / ((B + 1 : ℕ) : ℝ)) ^ (n - 2)) =
      ((M_star_B n B - (B ^ (n - 2) - B ^ 2) : ℕ) : ℝ) := by
  have hb : (B : ℝ) + 1 ≠ 0 := by positivity
  have hq : 1 - (1 / ((B : ℝ) + 1)) = (B : ℝ) / ((B : ℝ) + 1) := by field_simp; ring
  rw [M_star_B_sub_secondGap_B_eq hn hB]
  have hB2_1_le : (B + 1) * B ^ (n - 2) ≤ (B + 1) ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left (B + 1) (Nat.pow_le_pow_left (Nat.le_succ B) _)
  rw [Nat.cast_add _ (B * (B + 1)), Nat.cast_sub hB2_1_le]
  push_cast
  rw [hq]
  have hpow1 : ((B : ℝ) + 1) ^ n = ((B : ℝ) + 1) * ((B : ℝ) + 1) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : ((B : ℝ) + 1) ^ n = ((B : ℝ) + 1) ^ 2 * ((B : ℝ) + 1) ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  have hinv : (1 / ((B : ℝ) + 1)) ^ (n - 2) * ((B : ℝ) + 1) ^ (n - 2) = 1 := by
    rw [← mul_pow, one_div_mul_cancel hb, one_pow]
  have hdiv :
      ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 2) * ((B : ℝ) + 1) ^ (n - 2) = (B : ℝ) ^ (n - 2) := by
    rw [← mul_pow, div_mul_cancel₀ _ hb]
  calc
    ((B : ℝ) + 1) ^ n *
        (1 / ((B : ℝ) + 1) - 1 / ((B : ℝ) + 1) * ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 2) +
          (B : ℝ) / ((B : ℝ) + 1) * (1 / ((B : ℝ) + 1)) ^ (n - 2))
      = (((B : ℝ) + 1) * ((B : ℝ) + 1) ^ (n - 1)) * (1 / ((B : ℝ) + 1)) -
          (((B : ℝ) + 1) ^ 2 * ((B : ℝ) + 1) ^ (n - 2)) *
            (1 / ((B : ℝ) + 1) * ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 2)) +
          (((B : ℝ) + 1) ^ 2 * ((B : ℝ) + 1) ^ (n - 2)) *
            ((B : ℝ) / ((B : ℝ) + 1) * (1 / ((B : ℝ) + 1)) ^ (n - 2)) := by
        rw [← hpow1, ← hpow2]; ring
    _ = ((B : ℝ) + 1) ^ (n - 1) -
          ((B : ℝ) + 1) * (((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 2) * ((B : ℝ) + 1) ^ (n - 2)) +
          (B : ℝ) * ((B : ℝ) + 1) *
            ((1 / ((B : ℝ) + 1)) ^ (n - 2) * ((B : ℝ) + 1) ^ (n - 2)) := by
        field_simp [hb]
    _ = ((B : ℝ) + 1) ^ (n - 1) - ((B : ℝ) + 1) * (B : ℝ) ^ (n - 2) + (B : ℝ) * ((B : ℝ) + 1) := by
        rw [hdiv, hinv, mul_one]

/-- $B$-parameter second-level gap inequality (`\label{thm:generalB}` (ii)): for $5 \le n$ and
$2 \le B$, every kernel-free MLS other than the one-flip stars satisfies
$\Lambda_B(M) \le M_n^*(B) - (B^{n - 2} - B^2)$. -/
theorem Lambda_B_le_secondLevel_of_ne_oneFlipStar {n B : ℕ} (hn : 5 ≤ n) (hB : 2 ≤ B)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hne : ∀ a : Fin n, M ≠ oneFlipStar n a) :
    Lambda_B n B M ≤ M_star_B n B - (B ^ (n - 2) - B ^ 2) := by
  let p : ℝ := 1 / ((B + 1 : ℕ) : ℝ)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 / 2 := by
    dsimp [p]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    push_cast; linarith
  have hmu := mu_p_le_secondLevel_of_ne_oneFlipStar hn hp0 hp1 hM hkf hne
  have hreal : (Lambda_B n B M : ℝ) ≤ ((M_star_B n B - (B ^ (n - 2) - B ^ 2) : ℕ) : ℝ) := by
    rw [Lambda_B_eq_cast_mul_mu_p, ← cast_pow_mul_mu_p_secondLevel (by omega) (by omega)]
    exact mul_le_mul_of_nonneg_left hmu (by positivity)
  exact Nat.cast_le.mp hreal

/-- $B$-parameter second-level equality classification (`\label{thm:generalB}` (ii)): for
$5 \le n$ and $2 \le B$, the equality set is independent of $B$ and coincides with the binary
second-level equality set. -/
theorem Lambda_B_eq_secondLevel_iff_of_five_le {n B : ℕ} (hn : 5 ≤ n) (hB : 2 ≤ B)
    {M : Finset (Finset (Fin n))} :
    (IsMLS n M ∧ IsKernelFree n M ∧ (∀ a : Fin n, M ≠ oneFlipStar n a) ∧
        Lambda_B n B M = M_star_B n B - (B ^ (n - 2) - B ^ 2)) ↔
      (∃ (a : Fin n) (B' : Finset (Fin n)), a ∉ B' ∧ #B' = n - 2 ∧ M = oneDefect n a B') ∨
        (n = 5 ∧ ∃ T : Finset (Fin n), #T = 3 ∧ M = akBall n T 2) := by
  let p : ℝ := 1 / ((B + 1 : ℕ) : ℝ)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 / 2 := by
    dsimp [p]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    push_cast; linarith
  have hpos_pow : ((B + 1 : ℕ) : ℝ) ^ n ≠ 0 := by positivity
  rw [← mu_p_eq_secondLevel_iff hn hp0 hp1]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.cast_inj (R := ℝ), Lambda_B_eq_cast_mul_mu_p,
    ← cast_pow_mul_mu_p_secondLevel (by omega) (by omega)]
  exact mul_right_inj' hpos_pow

/-- For $6 \le n$ and $2 \le B$, only the one-defect systems attain the $B$-parameter second
level (`\label{thm:generalB}` (ii)). -/
theorem Lambda_B_eq_secondLevel_iff_of_six_le {n B : ℕ} (hn : 6 ≤ n) (hB : 2 ≤ B)
    {M : Finset (Finset (Fin n))} :
    (IsMLS n M ∧ IsKernelFree n M ∧ (∀ a : Fin n, M ≠ oneFlipStar n a) ∧
        Lambda_B n B M = M_star_B n B - (B ^ (n - 2) - B ^ 2)) ↔
      ∃ (a : Fin n) (B' : Finset (Fin n)), a ∉ B' ∧ #B' = n - 2 ∧ M = oneDefect n a B' := by
  rw [Lambda_B_eq_secondLevel_iff_of_five_le (by omega) hB]
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact h
    · omega
  · exact Or.inl

/-- $B$-parameter spectral gap (`\label{thm:generalB}` (ii)): for $5 \le n$ and $2 \le B$, no
kernel-free MLS has $\Lambda_B$-value strictly between $M_n^*(B) - (B^{n - 2} - B^2)$ and
$M_n^*(B)$. -/
theorem no_kernelFreeMLS_Lambda_B_between_secondLevel_and_M_star_B {n B : ℕ}
    (hn : 5 ≤ n) (hB : 2 ≤ B) :
    ¬ ∃ M : Finset (Finset (Fin n)), IsMLS n M ∧ IsKernelFree n M ∧
      M_star_B n B - (B ^ (n - 2) - B ^ 2) < Lambda_B n B M ∧ Lambda_B n B M < M_star_B n B := by
  rintro ⟨M, hM, hkf, hgt, hlt⟩
  by_cases hstar : ∃ a : Fin n, M = oneFlipStar n a
  · obtain ⟨a, rfl⟩ := hstar
    rw [Lambda_B_oneFlipStar (by omega) a] at hlt
    exact lt_irrefl _ hlt
  · push Not at hstar
    have hle := Lambda_B_le_secondLevel_of_ne_oneFlipStar hn hB hM hkf hstar
    omega

end GeneralBLevelOneAndTwo

/-! ### 3. Small-$n$ Spectrum Checks -/

section SmallSpectrum

/-- Table `\ref{tab:spectrum}`: $M_4^* = 21$. -/
theorem M_star_four_eq : M_star 4 = 21 := by decide

/-- Table `\ref{tab:spectrum}`: $M_5^* = 67$. -/
theorem M_star_five_eq : M_star 5 = 67 := by decide

/-- Table `\ref{tab:spectrum}`: $M_6^* = 213$. -/
theorem M_star_six_eq : M_star 6 = 213 := by decide

/-- Table `\ref{tab:spectrum}`: the second level at $n = 5$ is $M_5^* - (2^3 - 4) = 63$. -/
theorem secondLevel_five_eq : M_star 5 - (2 ^ (5 - 2) - 4) = 63 := by decide

/-- Table `\ref{tab:spectrum}`: the second level at $n = 6$ is $M_6^* - (2^4 - 4) = 201$. -/
theorem secondLevel_six_eq : M_star 6 - (2 ^ (6 - 2) - 4) = 201 := by decide

end SmallSpectrum

end Papers.arxiv_2607_16040
