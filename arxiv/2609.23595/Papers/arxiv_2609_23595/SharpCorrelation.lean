module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23595.Defs
public import Papers.arxiv_2609_23595.Fourier
public import Papers.arxiv_2609_23595.Halmos
public import Papers.arxiv_2609_23595.Chvatal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Correlation Inequality, Stability, and Extremizers for Chvátal

Formalization of Section 4 of Peter Keevash's paper *On Kahn's flow conjecture*
(`arXiv:2609.23595`). All proofs use only standard Lean axioms.

## Main results
- `cll_deficit_eq`, `maxInfWeight_le_harmonic_cov`, `maxInfWeight_eq_harmonic_cov_iff`,
  `maxInfWeight_eq_zero_of_cov_add_eq_zero`: Proposition 4.1, exact deficit, inequality,
  equality criterion, and trivial case for $W(f, g) \le \frac{2ab}{a+b}$.
- `antipodal_deficit_eq`: exact deficit identity for antipodal $g$.
- `antipodal_equality_iff`, `antipodal_fourier_stability`, `antipodal_junta_stability`,
  `antipodal_dictator_stability`, `antipodal_dictator_eq_of_eq`: Theorem 4.2, equality criterion,
  Fourier tail stability, monotone junta approximation, and unique-minimizer dictator stability.
- `chvatal_equality_junta`, `chvatal_equality_star_of_card_le_two`: Corollary 4.3, extremizer
  junta structure and star rigidity for $|J| \le 2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators

variable {n : ℕ}

private lemma two_pow_pos'' (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
private lemma two_pow_ne_zero'' (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := ne_of_gt (two_pow_pos'' m)

/-! ### Core Halmos Moment Identities -/

private lemma dualBool_eq_indicator_dualFamily {g : Finset (Fin n) → ℝ} (hg : IsBoolValued g) :
    dualBool g = indicator (dualFamily (supportFamily g)) := funext fun x => by
  simp only [dualBool_apply, indicator_apply, mem_dualFamily, mem_supportFamily]
  rcases isBoolValued_iff.mp hg xᶜ with h | h <;> simp [h]

private lemma card_dualFamily_add_card (G : Finset (Finset (Fin n))) :
    (dualFamily G).card + G.card = 2 ^ n := by
  have h1 : (Finset.univ.filter fun S : Finset (Fin n) => Sᶜ ∈ G).card = G.card :=
    Finset.card_bij (fun S _ => Sᶜ) (fun _ hS => (Finset.mem_filter.mp hS).2)
      (fun _ _ _ _ h => compl_injective h) (fun S hS => ⟨Sᶜ, by simp [hS], compl_compl S⟩)
  have hdisj : Disjoint (dualFamily G) (Finset.univ.filter fun S : Finset (Fin n) => Sᶜ ∈ G) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_dualFamily.mp h1) (Finset.mem_filter.mp h2).2
  have hunion : dualFamily G ∪ (Finset.univ.filter fun S : Finset (Fin n) => Sᶜ ∈ G) =
      Finset.univ := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_dualFamily]; tauto
  rw [← h1, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

private lemma halmos_dim_and_sum_eq {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    (Module.finrank ℝ (halmosRemainder U V) : ℝ) =
      (2 : ℝ) ^ n * (cov f g + cov f (dualBool g)) ∧
    ∑ j, halmosEigenvalues U V j = (2 : ℝ) ^ n * cov f (dualBool g) := by
  set F := supportFamily f; set G := supportFamily g
  set U := supportSubspace F; set V := fourierSubspace G
  obtain ⟨hdim0, hdim1⟩ := endpoints_dimensions
    (hf_bool.monotone_iff_isUpperSet_supportFamily.mp hf_mono)
    (hg_bool.monotone_iff_isUpperSet_supportFamily.mp hg_mono)
  have hrem := finrank_halmosRemainder U V
  rw [show Module.finrank ℝ (U ⊓ V : Submodule ℝ _) = (F \ dualFamily G).card from hdim1,
    show Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ _) = (F \ G).card from hdim0,
    show Module.finrank ℝ U = F.card from finrank_supportSubspace F] at hrem
  have hs1 := Finset.card_sdiff_add_card_inter F G
  have hs2 := Finset.card_sdiff_add_card_inter F (dualFamily G)
  have hdual_card : ((dualFamily G).card : ℝ) + (G.card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_dualFamily_add_card G
  have h2n := two_pow_ne_zero'' n
  have ha : (2 : ℝ) ^ n * cov f g = ((F ∩ G).card : ℝ) -
      (F.card : ℝ) * (G.card : ℝ) / (2 : ℝ) ^ n := by
    rw [hf_bool.eq_indicator_supportFamily, hg_bool.eq_indicator_supportFamily, cov_indicator]
    field_simp [h2n]; rfl
  have hb : (2 : ℝ) ^ n * cov f (dualBool g) = ((F ∩ dualFamily G).card : ℝ) -
      (F.card : ℝ) * ((dualFamily G).card : ℝ) / (2 : ℝ) ^ n := by
    rw [hf_bool.eq_indicator_supportFamily, dualBool_eq_indicator_dualFamily hg_bool,
      cov_indicator]; field_simp [h2n]; rfl
  have hm_cast : (Module.finrank ℝ (halmosRemainder U V) : ℝ) + (F.card : ℝ) =
      ((F ∩ G).card : ℝ) + ((F ∩ dualFamily G).card : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ (halmosRemainder U V) + F.card =
      (F ∩ G).card + (F ∩ dualFamily G).card by omega)
  have htr := trace_compression_eq U V
  rw [trace_compression_support_fourier F G,
    show Module.finrank ℝ (U ⊓ V : Submodule ℝ _) = (F \ dualFamily G).card from hdim1] at htr
  have hs2_cast : ((F \ dualFamily G).card : ℝ) + ((F ∩ dualFamily G).card : ℝ) =
      (F.card : ℝ) := by exact_mod_cast hs2
  have hfrac : (F.card : ℝ) * (G.card : ℝ) / (2 : ℝ) ^ n =
      (F.card : ℝ) - (F.card : ℝ) * ((dualFamily G).card : ℝ) / (2 : ℝ) ^ n := by
    rw [show (G.card : ℝ) = (2 : ℝ) ^ n - ((dualFamily G).card : ℝ) by linarith]; field_simp [h2n]
  exact ⟨by rw [mul_add, ha, hb, hfrac]; linarith, by rw [hb]; linarith⟩

private lemma energy_sub_maxInfWeight_eq (f g : Finset (Fin n) → ℝ) :
    energy g f - maxInfWeight f g = ∑ T : Finset (Fin n),
      if hT : T.Nonempty then fourierCoeff g T ^ 2 * (flipEnergy 2 T f - T.sup' hT (inf f))
      else 0 := by
  have henergy : energy g f = ∑ T : Finset (Fin n),
      if T.Nonempty then fourierCoeff g T ^ 2 * flipEnergy 2 T f else 0 := by
    rw [energy_def, ← Finset.sum_filter]; congr 1; ext T; simp [Finset.nonempty_iff_ne_empty]
  rw [henergy, maxInfWeight_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ => by by_cases hT : T.Nonempty <;> simp [hT, mul_sub]

private lemma inf_le_flipEnergy_two {f : Finset (Fin n) → ℝ} (hf_bool : IsBoolValued f)
    (hf_mono : Monotone f) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    inf f i ≤ flipEnergy 2 T f := by
  rw [← (flipEnergy_singleton_eq_inf hf_bool i).2]
  exact flipEnergy_ge_singleton hf_mono (Or.inr rfl) hi

private lemma cll_term_nonneg {f : Finset (Fin n) → ℝ} (hf_bool : IsBoolValued f)
    (hf_mono : Monotone f) (g : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    0 ≤ if hT : T.Nonempty then
      fourierCoeff g T ^ 2 * (flipEnergy 2 T f - T.sup' hT (inf f)) else 0 := by
  split_ifs with hT
  · exact mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (Finset.sup'_le hT (inf f) fun _ hi =>
        inf_le_flipEnergy_two hf_bool hf_mono hi))
  · exact le_rfl

private lemma inf_nonneg (f : Finset (Fin n) → ℝ) (i : Fin n) : 0 ≤ inf f i := by
  classical rw [inf_def]; positivity

private lemma halmos_var_nonneg (U V : Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n)))) (c : ℝ) :
    0 ≤ (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - c) ^ 2) :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma antipodal_term_nonneg {f : Finset (Fin n) → ℝ} (hf_bool : IsBoolValued f)
    (hf_mono : Monotone f) (g : Finset (Fin n) → ℝ) (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    (T : Finset (Fin n)) (hT : T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n)))) :
    0 ≤ fourierCoeff g T ^ 2 * (flipEnergy 2 T f - Finset.univ.inf' hne (inf f)) := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hT).2
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    ((Finset.inf'_le (inf f) (Finset.mem_univ i)).trans (inf_le_flipEnergy_two hf_bool hf_mono hi)))

private lemma univ_nonempty_of_antipodal {g : Finset (Fin n) → ℝ}
    (hg_bool : IsBoolValued g) (hg_ant : IsBoolAntipodal g) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩

private lemma halmos_sq_sum_eq {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hg_bool : IsBoolValued g) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    ∑ j, halmosEigenvalues U V j ^ 2 =
      (∑ j, halmosEigenvalues U V j) - ((2 : ℝ) ^ n / 2) * energy g f := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  have htr := trace_compression_sub_sq_eq U V
  rw [trace_compression_sub_sq_eq_energy hf_bool hg_bool] at htr
  have hexp : ∑ j, halmosEigenvalues U V j * (1 - halmosEigenvalues U V j) =
      (∑ j, halmosEigenvalues U V j) - ∑ j, halmosEigenvalues U V j ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-! ### Proposition 4.1: Sharp Chang–Liu–Liu Inequality and Deficit -/

/-- Exact spectral and flip-energy deficit for the harmonic-mean covariance bound
$W(f, g) \le \frac{2ab}{a+b}$ for increasing Boolean functions $f, g$ with $a + b > 0$. -/
theorem cll_deficit_eq {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hpos : 0 < cov f g + cov f (dualBool g)) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    let lamBar := cov f (dualBool g) / (cov f g + cov f (dualBool g))
    2 * cov f g * cov f (dualBool g) / (cov f g + cov f (dualBool g)) - maxInfWeight f g =
      (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - lamBar) ^ 2) +
        ∑ T : Finset (Fin n),
          if hT : T.Nonempty then
            fourierCoeff g T ^ 2 * (flipEnergy 2 T f - T.sup' hT (inf f))
          else 0 := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  set a := cov f g; set b := cov f (dualBool g); set lamBar := b / (a + b)
  obtain ⟨hm, hsum⟩ := halmos_dim_and_sum_eq hf_bool hf_mono hg_bool hg_mono
  have hsq := halmos_sq_sum_eq hf_bool hg_bool
  have hvar : ∑ j, (halmosEigenvalues U V j - lamBar) ^ 2 =
      (∑ j, halmosEigenvalues U V j ^ 2) - 2 * lamBar * (∑ j, halmosEigenvalues U V j) +
        (Module.finrank ℝ (halmosRemainder U V) : ℝ) * lamBar ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∀ j, 2 * halmosEigenvalues U V j * lamBar =
        (2 * lamBar) * halmosEigenvalues U V j from fun _ => by ring,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfirst : 2 * a * b / (a + b) - energy g f =
      (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - lamBar) ^ 2) := by
    rw [hvar, hsq, hsum, hm]
    have h2n := two_pow_ne_zero'' n; have hab : a + b ≠ 0 := ne_of_gt hpos
    dsimp only [lamBar]; field_simp [h2n, hab]; ring
  rw [show 2 * a * b / (a + b) - maxInfWeight f g =
      (2 * a * b / (a + b) - energy g f) + (energy g f - maxInfWeight f g) by ring,
    hfirst, energy_sub_maxInfWeight_eq]

/-- For increasing Boolean functions $f, g$ with $\mathrm{Cov}(f, g) + \mathrm{Cov}(f, g^\dagger)
> 0$, the weighted maximum influence satisfies $W(f, g) \le \frac{2ab}{a+b}$. -/
theorem maxInfWeight_le_harmonic_cov {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hpos : 0 < cov f g + cov f (dualBool g)) :
    maxInfWeight f g ≤ 2 * cov f g * cov f (dualBool g) / (cov f g + cov f (dualBool g)) := by
  have hdef := cll_deficit_eq hf_bool hf_mono hg_bool hg_mono hpos; dsimp only at hdef
  have h1 := halmos_var_nonneg (supportSubspace (supportFamily f))
    (fourierSubspace (supportFamily g)) (cov f (dualBool g) / (cov f g + cov f (dualBool g)))
  have h2 := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => cll_term_nonneg hf_bool hf_mono g T
  linarith

/-- Equality criterion in the harmonic-mean covariance bound: $W(f, g) = \frac{2ab}{a+b}$ if and
only if every Halmos eigenvalue equals $\bar{\lambda} = \frac{b}{a+b}$ and
$\mathcal{E}_T^{(2)}(f) = \max_{i \in T} \mathrm{Inf}_i[f]$ whenever $\widehat{g}(T) \ne 0$. -/
theorem maxInfWeight_eq_harmonic_cov_iff {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hpos : 0 < cov f g + cov f (dualBool g)) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    let lamBar := cov f (dualBool g) / (cov f g + cov f (dualBool g))
    maxInfWeight f g = 2 * cov f g * cov f (dualBool g) / (cov f g + cov f (dualBool g)) ↔
      (∀ j, halmosEigenvalues U V j = lamBar) ∧
      (∀ T (hT : T.Nonempty), fourierCoeff g T ≠ 0 → flipEnergy 2 T f = T.sup' hT (inf f)) := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  set lamBar := cov f (dualBool g) / (cov f g + cov f (dualBool g))
  have hdef := cll_deficit_eq hf_bool hf_mono hg_bool hg_mono hpos; dsimp only at hdef
  have h1_nn := halmos_var_nonneg U V lamBar
  have h2_nn := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => cll_term_nonneg hf_bool hf_mono g T
  refine ⟨fun heq => ?_, fun ⟨hlam, hflip⟩ => ?_⟩
  · have hz1 : (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - lamBar) ^ 2) = 0 := by linarith
    have hz2 : ∑ T : Finset (Fin n), (if hT : T.Nonempty then
        fourierCoeff g T ^ 2 * (flipEnergy 2 T f - T.sup' hT (inf f)) else 0) = 0 := by linarith
    refine ⟨fun j => sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
        ((mul_eq_zero.mp hz1).resolve_left (by positivity)) j (Finset.mem_univ j))),
      fun T hT hgT => ?_⟩
    have hT0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ =>
      cll_term_nonneg hf_bool hf_mono g S).mp hz2 T (Finset.mem_univ T)
    simp only [hT, ↓reduceDIte, mul_eq_zero] at hT0
    exact sub_eq_zero.mp (hT0.resolve_left (pow_ne_zero 2 hgT))
  · dsimp only [U, V, lamBar] at hlam
    rw [Finset.sum_eq_zero fun j _ => by simp [hlam j],
      Finset.sum_eq_zero fun T _ => by
        split_ifs with hT
        · by_cases hgT : fourierCoeff g T = 0 <;> simp [hgT, hflip T hT]
        · rfl, mul_zero, add_zero] at hdef
    linarith

/-- Trivial case of the harmonic-mean covariance bound: if
$\mathrm{Cov}(f, g) + \mathrm{Cov}(f, g^\dagger) = 0$, then $W(f, g) = 0$. -/
theorem maxInfWeight_eq_zero_of_cov_add_eq_zero {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hzero : cov f g + cov f (dualBool g) = 0) :
    maxInfWeight f g = 0 := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  obtain ⟨hm, _⟩ := halmos_dim_and_sum_eq hf_bool hf_mono hg_bool hg_mono
  rw [hzero, mul_zero] at hm
  have hm0 : Module.finrank ℝ (halmosRemainder U V) = 0 := by exact_mod_cast hm
  have htr := trace_compression_sub_sq_eq U V
  rw [trace_compression_sub_sq_eq_energy hf_bool hg_bool,
    Finset.sum_eq_zero fun j _ => by have := j.isLt; omega] at htr
  have henergy0 : energy g f = 0 := (mul_eq_zero.mp htr).resolve_left (by positivity)
  have hdiff := energy_sub_maxInfWeight_eq f g
  have hnn := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => cll_term_nonneg hf_bool hf_mono g T
  have hge : 0 ≤ maxInfWeight f g := by
    rw [maxInfWeight_def]; refine Finset.sum_nonneg fun T _ => ?_
    split_ifs with hT
    · obtain ⟨i, hi⟩ := hT
      exact mul_nonneg (sq_nonneg _) ((inf_nonneg f i).trans (Finset.le_sup' (inf f) hi))
    · exact le_rfl
  linarith

/-! ### Antipodal Deficit Identity and Theorem 4.2 (Stability) -/

/-- Exact deficit identity for increasing Boolean $f, g$ with $g$ antipodal (valid even when
$\mathrm{Cov}(f, g) = 0$):
$\mathrm{Cov}(f, g) - \frac{\eta}{4} = \frac{2}{2^n}\sum_j (\lambda_j - \frac{1}{2})^2
+ \sum_{T \ne \emptyset} \widehat{g}(T)^2 (\mathcal{E}_T^{(2)}(f) - \eta)$. -/
theorem antipodal_deficit_eq {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    let η := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f)
    cov f g - η / 4 =
      (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - 1 / 2) ^ 2) +
        ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
          fourierCoeff g T ^ 2 * (flipEnergy 2 T f - η) := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  set η := Finset.univ.inf' (univ_nonempty_of_antipodal hg_bool hg_ant) (inf f)
  obtain ⟨hm, _⟩ := halmos_dim_and_sum_eq hf_bool hf_mono hg_bool hg_mono
  rw [show dualBool g = g from funext fun x => by
    rw [dualBool_apply]; linarith [isBoolAntipodal_iff.mp hg_ant x]] at hm
  have hsq := halmos_sq_sum_eq hf_bool hg_bool
  have hvar : ∑ j, (halmosEigenvalues U V j - 1 / 2) ^ 2 =
      (∑ j, halmosEigenvalues U V j ^ 2) - (∑ j, halmosEigenvalues U V j) +
        (Module.finrank ℝ (halmosRemainder U V) : ℝ) / 4 := by
    simp_rw [show ∀ j, (halmosEigenvalues U V j - 1 / 2) ^ 2 =
        halmosEigenvalues U V j ^ 2 - halmosEigenvalues U V j + 1 / 4 from fun _ => by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hfirst : cov f g - energy g f =
      (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - 1 / 2) ^ 2) := by
    rw [hvar, hsq, hm]; have h2n := two_pow_ne_zero'' n; field_simp [h2n]; ring
  have hsecond : energy g f - η / 4 =
      ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
        fourierCoeff g T ^ 2 * (flipEnergy 2 T f - η) := by
    rw [energy_def, show η / 4 = (1 / 4 : ℝ) * η by ring,
      ← hg_ant.sum_nonempty_fourierCoeff_sq hg_bool, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Equality criterion in the antipodal correlation inequality:
$\mathrm{Cov}(f, g) = \eta / 4$ if and only if every Halmos eigenvalue equals $1/2$ and
$\mathcal{E}_T^{(2)}(f) = \eta$ for every nonempty $T$ with $\widehat{g}(T) \ne 0$. -/
theorem antipodal_equality_iff {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) :
    let U := supportSubspace (supportFamily f)
    let V := fourierSubspace (supportFamily g)
    let η := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f)
    cov f g = η / 4 ↔
      (∀ j, halmosEigenvalues U V j = 1 / 2) ∧
      (∀ T : Finset (Fin n), T ≠ ∅ → fourierCoeff g T ≠ 0 → flipEnergy 2 T f = η) := by
  set U := supportSubspace (supportFamily f); set V := fourierSubspace (supportFamily g)
  let hne := univ_nonempty_of_antipodal hg_bool hg_ant
  set η := Finset.univ.inf' hne (inf f)
  have hdef := antipodal_deficit_eq hf_bool hf_mono hg_bool hg_mono hg_ant; dsimp only at hdef
  have h1_nn := halmos_var_nonneg U V (1 / 2)
  have hterm_nn := antipodal_term_nonneg hf_bool hf_mono g hne
  have h2_nn := Finset.sum_nonneg hterm_nn
  refine ⟨fun heq => ?_, fun ⟨hlam, hflip⟩ => ?_⟩
  · have hz1 : (2 / (2 : ℝ) ^ n) * (∑ j, (halmosEigenvalues U V j - 1 / 2) ^ 2) = 0 := by linarith
    have hz2 : ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
        fourierCoeff g T ^ 2 * (flipEnergy 2 T f - η) = 0 := by linarith
    exact ⟨fun j => sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
        ((mul_eq_zero.mp hz1).resolve_left (by positivity)) j (Finset.mem_univ j))),
      fun T hT hgT => sub_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hz2 T (by simp [hT]))).resolve_left
        (pow_ne_zero 2 hgT))⟩
  · dsimp only [U, V] at hlam; dsimp only [η] at hflip
    rw [Finset.sum_eq_zero fun j _ => by simp [hlam j],
      Finset.sum_eq_zero fun T hT => by
        by_cases hgT : fourierCoeff g T = 0 <;> simp [hgT, hflip T (Finset.mem_filter.mp hT).2],
      mul_zero, add_zero] at hdef
    linarith

/-- Fourier tail stability: for $\delta > 0$ and $J_\delta = \{i : \mathrm{Inf}_i[f] < \eta +
\delta\}$, $\|g - \mathbb{E}[g \mid X_{J_\delta}]\|_2^2 = \sum_{T \not\subseteq J_\delta}
\widehat{g}(T)^2 \le (\mathrm{Cov}(f, g) - \eta / 4) / \delta$. -/
theorem antipodal_fourier_stability {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) {δ : ℝ} (hδ : 0 < δ) :
    let η := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f)
    let J := Finset.univ.filter fun i : Fin n => inf f i < η + δ
    expect (fun x => (g x - condExpectOn J g x) ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ J), fourierCoeff g T ^ 2 ∧
    ∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ J), fourierCoeff g T ^ 2 ≤
      (cov f g - η / 4) / δ := by
  let hne := univ_nonempty_of_antipodal hg_bool hg_ant
  set η := Finset.univ.inf' hne (inf f)
  set J := Finset.univ.filter fun i : Fin n => inf f i < η + δ
  refine ⟨expect_sq_sub_condExpectOn J g, (le_div_iff₀ hδ).mpr ?_⟩
  have hdef := antipodal_deficit_eq hf_bool hf_mono hg_bool hg_mono hg_ant; dsimp only at hdef
  have h1_nn := halmos_var_nonneg (supportSubspace (supportFamily f))
    (fourierSubspace (supportFamily g)) (1 / 2)
  have hsub : Finset.univ.filter (fun T : Finset (Fin n) => ¬ T ⊆ J) ⊆
      Finset.univ.filter (· ≠ (∅ : Finset (Fin n))) := fun T hT => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rintro rfl; exact hT (Finset.empty_subset J)
  have hbound : (∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ J), fourierCoeff g T ^ 2) * δ ≤
      ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
        fourierCoeff g T ^ 2 * (flipEnergy 2 T f - η) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun T hT => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hT _ =>
        antipodal_term_nonneg hf_bool hf_mono g hne T hT)
    obtain ⟨i, hiT, hiJ⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hT).2
    have hinf_ge : η + δ ≤ inf f i := by simpa [J, Finset.mem_filter] using hiJ
    exact mul_le_mul_of_nonneg_left (by linarith [inf_le_flipEnergy_two hf_bool hf_mono hiT])
      (sq_nonneg _)
  linarith

/-- Monotone junta stability: for $\delta > 0$, rounding $\mathbb{E}[g \mid X_{J_\delta}]$ at
$1/2$ yields an increasing Boolean $J_\delta$-junta $g_\delta$ with
$\mathbb{P}(g \ne g_\delta) \le 2(\mathrm{Cov}(f, g) - \eta / 4) / \delta$. -/
theorem antipodal_junta_stability {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) {δ : ℝ} (hδ : 0 < δ) :
    let η := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f)
    let J := Finset.univ.filter fun i : Fin n => inf f i < η + δ
    ∃ g_δ : Finset (Fin n) → ℝ,
      IsBoolValued g_δ ∧ Monotone g_δ ∧ IsJunta J g_δ ∧
      disagreeProb g g_δ ≤ 2 * (cov f g - η / 4) / δ := by
  classical
  let hne := univ_nonempty_of_antipodal hg_bool hg_ant
  set η := Finset.univ.inf' hne (inf f)
  set J := Finset.univ.filter fun i : Fin n => inf f i < η + δ
  let π := condExpectOn J g; let g_δ : Finset (Fin n) → ℝ := fun x => if 1 / 2 ≤ π x then 1 else 0
  have hfiber_le : ∀ y ∈ J.powerset,
      ∑ x ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = y),
        (if g x ≠ g_δ x then (1 : ℝ) else 0) ≤
      2 * ∑ x ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = y), (g x - π x) ^ 2 := by
    intro y hy
    have hyJ : y ∩ J = y := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hy)
    set Fy := Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = y)
    set p : ℝ := π y; set c : ℝ := (2 : ℝ) ^ (n - J.card)
    have hc_pos : 0 < c := two_pow_pos'' (n - J.card)
    have hπ_const : ∀ x ∈ Fy, π x = p := fun x hx =>
      isJunta_iff.mp (condExpectOn_isJunta J g) x y (by rw [(Finset.mem_filter.mp hx).2, hyJ])
    have hcard_Fy : (Fy.card : ℝ) = c := by
      have h1 : condExpectOn J (chi ∅) y = 1 := by
        rw [condExpectOn_eq_fourier_sum, Finset.sum_eq_single (∅ : Finset (Fin n))
          (fun T _ hT => by
            rw [fourierCoeff_chi, ite_eq_right_iff.mpr fun h => (hT h.symm).elim, zero_mul])
          (fun h => (h (Finset.empty_mem_powerset J)).elim), fourierCoeff_chi,
          ite_eq_left_iff.mpr fun h => (h rfl).elim, chi_empty_left, mul_one]
      rw [condExpectOn_def, hyJ] at h1; change (∑ z ∈ Fy, chi ∅ z) / c = 1 at h1
      rwa [show ∑ z ∈ Fy, chi ∅ z = (Fy.card : ℝ) by simp, div_eq_one_iff_eq hc_pos.ne'] at h1
    have hsum_g : ∑ x ∈ Fy, g x = c * p := by
      rw [show p = (∑ z ∈ Fy, g z) / c by change condExpectOn J g y = _; rw [condExpectOn_def, hyJ],
        mul_div_cancel₀ _ hc_pos.ne']
    have hp_01 : 0 ≤ p ∧ p ≤ 1 := by
      have h0 : 0 ≤ ∑ x ∈ Fy, g x := Finset.sum_nonneg fun x _ => by
        rcases isBoolValued_iff.mp hg_bool x with h | h <;> linarith
      have h1 : ∑ x ∈ Fy, g x ≤ ∑ _x ∈ Fy, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rcases isBoolValued_iff.mp hg_bool x with h | h <;> linarith
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_g, hcard_Fy] at h0 h1
      exact ⟨by nlinarith, by nlinarith⟩
    rw [show ∑ x ∈ Fy, (g x - π x) ^ 2 = c * (p * (1 - p)) by
      rw [show ∑ x ∈ Fy, (g x - π x) ^ 2 = ∑ x ∈ Fy, ((1 - 2 * p) * g x + p ^ 2) from
          Finset.sum_congr rfl fun x hx => by
            rw [hπ_const x hx]
            rcases isBoolValued_iff.mp hg_bool x with h | h <;> [simp [h]; (simp [h]; ring)],
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_g,
        hcard_Fy]; ring]
    by_cases hp_half : 1 / 2 ≤ p
    · have hdis : ∑ x ∈ Fy, (if g x ≠ g_δ x then (1 : ℝ) else 0) = c * (1 - p) := by
        rw [show ∑ x ∈ Fy, (if g x ≠ g_δ x then (1 : ℝ) else 0) = ∑ x ∈ Fy, (1 - g x) from
            Finset.sum_congr rfl fun x hx => by
              have : g_δ x = 1 := by
                simp only [g_δ, hπ_const x hx, ite_eq_left_iff.mpr fun h => (h hp_half).elim]
              rw [this]; rcases isBoolValued_iff.mp hg_bool x with h | h <;> simp [h],
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_Fy, hsum_g]; ring
      rw [hdis]; nlinarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hp_01.2)]
    · have hdis : ∑ x ∈ Fy, (if g x ≠ g_δ x then (1 : ℝ) else 0) = c * p := by
        rw [show ∑ x ∈ Fy, (if g x ≠ g_δ x then (1 : ℝ) else 0) = ∑ x ∈ Fy, g x from
            Finset.sum_congr rfl fun x hx => by
              have : g_δ x = 0 := by
                simp only [g_δ, hπ_const x hx, ite_eq_right_iff.mpr fun h => (hp_half h).elim]
              rw [this]; rcases isBoolValued_iff.mp hg_bool x with h | h <;> simp [h], hsum_g]
      rw [hdis]; nlinarith [mul_nonneg hc_pos.le hp_01.1]
  have hdis_le : disagreeProb g g_δ ≤ 2 * expect (fun x => (g x - π x) ^ 2) := by
    rw [disagreeProb_def, expect_def, ← mul_div_assoc,
      show ((Finset.univ.filter fun x => g x ≠ g_δ x).card : ℝ) =
        ∑ x : Finset (Fin n), if g x ≠ g_δ x then (1 : ℝ) else 0 by rw [Finset.sum_boole]]
    refine div_le_div_of_nonneg_right ?_ (two_pow_pos'' n).le
    have hmaps : ∀ x ∈ (Finset.univ : Finset (Finset (Fin n))), x ∩ J ∈ J.powerset :=
      fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => if g x ≠ g_δ x then (1 : ℝ) else 0),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun x => (g x - π x) ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum hfiber_le
  obtain ⟨hfourier_eq, hfourier_le⟩ :=
    antipodal_fourier_stability hf_bool hf_mono hg_bool hg_mono hg_ant hδ
  refine ⟨g_δ, isBoolValued_iff.mpr fun x => by dsimp only [g_δ]; split_ifs <;> simp,
    fun x y hxy => by
      have := condExpectOn_mono (J := J) hg_mono hxy; dsimp only [g_δ, π]; split_ifs <;> linarith,
    isJunta_iff.mpr fun x y hxy => by
      simp only [g_δ, π, isJunta_iff.mp (condExpectOn_isJunta J g) x y hxy], hdis_le.trans ?_⟩
  rw [hfourier_eq]; linarith [mul_div_assoc (2 : ℝ) (cov f g - η / 4) δ]

private lemma coordIndicator_eq_half_sub_chi (i : Fin n) (x : Finset (Fin n)) :
    coordIndicator i x = (1 - chi {i} x) / 2 := by
  by_cases hi : i ∈ x
  · rw [coordIndicator_apply, ite_eq_left_iff.mpr fun h => (h hi).elim, chi_apply,
      Finset.inter_comm, Finset.inter_singleton_of_mem hi]; norm_num
  · rw [coordIndicator_apply, ite_eq_right_iff.mpr fun h => (hi h).elim, chi_apply,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hi)]; norm_num

private lemma fourierCoeff_coordIndicator (i : Fin n) (T : Finset (Fin n)) :
    fourierCoeff (coordIndicator i) T =
      if T = ∅ then 1 / 2 else if T = {i} then -1 / 2 else 0 := by
  rw [show coordIndicator i = fun x => (1 / 2 : ℝ) * chi ∅ x - (1 / 2 : ℝ) * chi {i} x from
      funext fun x => by rw [coordIndicator_eq_half_sub_chi, chi_empty_left]; ring,
    fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_chi, fourierCoeff_chi]
  have hne : (∅ : Finset (Fin n)) ≠ {i} := (Finset.singleton_ne_empty i).symm
  by_cases h0 : T = ∅
  · subst h0; simp [hne.symm]
  · by_cases hi : T = {i}
    · subst hi; simp [hne]; ring
    · simp [h0, hi, Ne.symm h0, Ne.symm hi]

/-- Dictator stability: if a coordinate $i$ uniquely achieves the minimum influence $\eta$ with
gap $\gamma > 0$ ($\mathrm{Inf}_j[f] \ge \eta + \gamma$ for all $j \ne i$), then
$\mathbb{P}(g(X) \ne X_i) \le 2(\mathrm{Cov}(f, g) - \eta / 4) / \gamma$. -/
theorem antipodal_dictator_stability {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) (i : Fin n) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ j : Fin n, j ≠ i →
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f) + γ ≤
        inf f j) :
    disagreeProb g (coordIndicator i) ≤
      2 * (cov f g -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f) / 4) /
        γ := by
  classical
  let hne := univ_nonempty_of_antipodal hg_bool hg_ant
  set η := Finset.univ.inf' hne (inf f)
  have hJ_eq : Finset.univ.filter (fun j : Fin n => inf f j < η + γ) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hlt => by by_contra hji; linarith [hγ j hji], fun h => ?_⟩
    subst h; obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne (inf f)
    have hki : k = j := by by_contra hne'; linarith [hγ k hne']
    linarith [hki ▸ hk]
  obtain ⟨_, hfourier_le⟩ :=
    antipodal_fourier_stability hf_bool hf_mono hg_bool hg_mono hg_ant hγ_pos
  rw [hJ_eq] at hfourier_le
  set S := Finset.univ.filter (fun T : Finset (Fin n) => ¬ T ⊆ {i})
  set w : ℝ := ∑ T ∈ S, fourierCoeff g T ^ 2
  have hnotmem : ({i} : Finset (Fin n)) ∉ S := by simp [S]
  have hparseval : fourierCoeff g {i} ^ 2 + w = 1 / 4 := by
    have hsum := hg_ant.sum_nonempty_fourierCoeff_sq hg_bool
    rw [show Finset.univ.filter (· ≠ (∅ : Finset (Fin n))) = insert ({i} : Finset (Fin n)) S by
        ext T; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.subset_singleton_iff]
        have hsi : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
        exact ⟨fun h => by by_cases hTi : T = {i} <;> tauto,
          fun h => h.elim (fun hTi => hTi ▸ hsi) fun _ => by tauto⟩,
      Finset.sum_insert hnotmem] at hsum
    exact hsum
  have hcoeff_le_zero : fourierCoeff g {i} ≤ 0 := by
    have hcov_pos : 0 ≤ cov g (coordIndicator i) := by
      rw [cov_coordIndicator hg_mono i, (flipEnergy_singleton_eq_inf hg_bool i).1]
      linarith [inf_nonneg g i]
    have hcov_eq : cov g (coordIndicator i) = (-1 / 2 : ℝ) * fourierCoeff g {i} := by
      rw [cov_def, expect_coordIndicator,
        show (fun x => g x * coordIndicator i x) =
          fun x => (1 / 2 : ℝ) * g x - (1 / 2 : ℝ) * (g x * chi {i} x) from funext fun x => by
            rw [coordIndicator_eq_half_sub_chi]; ring,
        expect_sub, expect_smul, expect_smul, ← fourierCoeff_def]; ring
    linarith
  set r : ℝ := Real.sqrt (1 / 4 - w)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 / 4 - w := Real.sq_sqrt (by nlinarith [sq_nonneg (fourierCoeff g {i})])
  have hr_le : r ≤ 1 / 2 := by
    have := Finset.sum_nonneg fun T (_ : T ∈ S) => sq_nonneg (fourierCoeff g T); nlinarith
  have hcoeff_eq : fourierCoeff g {i} = -r := by nlinarith [neg_sq r]
  have hdis_eq : disagreeProb g (coordIndicator i) = w + (1 / 2 - r) ^ 2 := by
    rw [show disagreeProb g (coordIndicator i) = expect (fun x => (g x - coordIndicator i x) ^ 2) by
        rw [disagreeProb_def, expect_def]
        simp_rw [show ∀ x, (g x - coordIndicator i x) ^ 2 =
          if g x ≠ coordIndicator i x then (1 : ℝ) else 0 from fun x => by
            rcases isBoolValued_iff.mp hg_bool x with h1 | h1 <;>
              by_cases h2 : i ∈ x <;> simp [coordIndicator_apply, h1, h2], Finset.sum_boole],
      parseval, show (Finset.univ : Finset (Finset (Fin n))) = insert ∅ (insert {i} S) by
        ext T; simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Finset.subset_singleton_iff, true_iff]; tauto,
      Finset.sum_insert (by simp [S]), Finset.sum_insert hnotmem,
      show ∑ T ∈ S, fourierCoeff (fun x => g x - coordIndicator i x) T ^ 2 = w from
        Finset.sum_congr rfl fun T hT => by
          have hT_not := (Finset.mem_filter.mp hT).2
          rw [fourierCoeff_sub, fourierCoeff_coordIndicator]
          simp [show T ≠ ∅ from fun h => hT_not (h ▸ Finset.empty_subset _),
            show T ≠ {i} from fun h => hT_not (h ▸ Finset.Subset.refl _)],
      show fourierCoeff (fun x => g x - coordIndicator i x) ∅ ^ 2 = 0 by
        rw [fourierCoeff_sub, fourierCoeff_empty, hg_ant.expect_eq_half,
          fourierCoeff_coordIndicator]; simp,
      show fourierCoeff (fun x => g x - coordIndicator i x) {i} ^ 2 = (1 / 2 - r) ^ 2 by
        rw [fourierCoeff_sub, hcoeff_eq, fourierCoeff_coordIndicator]
        simp [Finset.singleton_ne_empty]; ring]; ring
  have h2w : disagreeProb g (coordIndicator i) ≤ 2 * w := by nlinarith
  exact h2w.trans (by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfourier_le (by norm_num))

/-- If $i$ is the unique influence minimizer of $f$ and $\mathrm{Cov}(f, g) = \eta / 4$, then
$g$ is the dictatorship $x_i$. -/
theorem antipodal_dictator_eq_of_eq {n : ℕ} {f g : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hg_bool : IsBoolValued g) (hg_mono : Monotone g)
    (hg_ant : IsBoolAntipodal g) (i : Fin n)
    (huniq : ∀ j : Fin n, j ≠ i →
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f) <
        inf f j)
    (heq : cov f g =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg_ant.n_pos hg_bool⟩⟩) (inf f) / 4) :
    g = coordIndicator i := by
  classical
  let hne := univ_nonempty_of_antipodal hg_bool hg_ant
  set η := Finset.univ.inf' hne (inf f)
  have hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ j : Fin n, j ≠ i → η + γ ≤ inf f j := by
    by_cases hrest : (Finset.univ.erase i).Nonempty
    · refine ⟨(Finset.univ.erase i).inf' hrest (fun j => inf f j - η),
        (Finset.lt_inf'_iff hrest).mpr fun j hj => by linarith [huniq j (Finset.mem_erase.mp hj).1],
        fun j hji => ?_⟩
      have hle := Finset.inf'_le (fun k => inf f k - η)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      linarith
    · exact ⟨1, by norm_num, fun j hji =>
        (hrest ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩).elim⟩
  obtain ⟨γ, hγ_pos, hγ⟩ := hgap
  have hdis := antipodal_dictator_stability hf_bool hf_mono hg_bool hg_mono hg_ant i hγ_pos hγ
  rw [heq, sub_self, mul_zero, zero_div, disagreeProb_def] at hdis
  have hcard0 : (Finset.univ.filter fun x => g x ≠ coordIndicator i x).card = 0 := by
    have hmul := mul_le_mul_of_nonneg_right hdis (two_pow_pos'' n).le
    rw [div_mul_cancel₀ _ (two_pow_ne_zero'' n), zero_mul] at hmul
    exact Nat.le_zero.mp (by exact_mod_cast hmul)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
  funext x; by_contra hne'; exact hcard0 (Finset.mem_univ x) hne'

/-! ### Corollary 4.3: Extremizers for Chvátal's Conjecture -/

private lemma one_sub_indicator_downset_props {D : Finset (Finset (Fin n))}
    (hD : IsLowerSet (D : Set (Finset (Fin n)))) :
    IsBoolValued (fun x => 1 - indicator D x) ∧ Monotone (fun x => 1 - indicator D x) :=
  ⟨isBoolValued_iff.mpr fun x => by by_cases hx : x ∈ D <;> simp [indicator_apply, hx],
    fun x y hxy => by
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;>
        first | exact (hx (hD hxy hy)).elim | simp [indicator_apply, hx, hy]⟩

private lemma quarter_inf_one_sub_indicator_downset {D : Finset (Finset (Fin n))}
    (hD : IsLowerSet (D : Set (Finset (Fin n)))) (i : Fin n) :
    (1 / 4 : ℝ) * inf (fun x => 1 - indicator D x) i =
      ((D.card : ℝ) / 2 - ((downsetStar D i).card : ℝ)) / (2 : ℝ) ^ n := by
  obtain ⟨hf_bool, hf_mono⟩ := one_sub_indicator_downset_props hD
  let f : Finset (Fin n) → ℝ := fun x => 1 - indicator D x
  rw [show (1 / 4 : ℝ) * inf f i = cov f (coordIndicator i) by
      rw [cov_coordIndicator hf_mono i, (flipEnergy_singleton_eq_inf hf_bool i).1],
    show f = fun x => (-1 : ℝ) * indicator D x + 1 from funext fun x => by dsimp only [f]; ring,
    cov_add_const_left, cov_smul_left, cov_def, expect_indicator, expect_coordIndicator,
    show (fun x => indicator D x * coordIndicator i x) = indicator (downsetStar D i) from
      funext fun x => by
        by_cases hxD : x ∈ D <;> by_cases hxi : i ∈ x <;>
          simp [indicator_apply, coordIndicator_apply, mem_downsetStar, hxD, hxi],
    expect_indicator]; ring

/-- Extremizers for Chvátal's conjecture: if $\mathcal{I} \subseteq \mathcal{D}$ is an
intersecting subfamily of a downset $\mathcal{D}$ with $|\mathcal{I}| = M = \max_i
|\mathcal{D}(i)|$, then $\mathcal{I} = \mathcal{D} \cap \mathcal{B}$ for some maximal
intersecting $J$-junta $\mathcal{B}$, where $J = \{i : |\mathcal{D}(i)| = M\}$. -/
theorem chvatal_equality_junta {n : ℕ} {D I : Finset (Finset (Fin n))}
    (hD : IsLowerSet (D : Set (Finset (Fin n)))) (hID : I ⊆ D)
    (hI : (I : Set (Finset (Fin n))).Intersecting)
    (hcard : I.card = Finset.univ.sup fun i : Fin n => (downsetStar D i).card) :
    let M := Finset.univ.sup fun i : Fin n => (downsetStar D i).card
    let J := Finset.univ.filter fun i : Fin n => (downsetStar D i).card = M
    ∃ B : Finset (Finset (Fin n)),
      (B : Set (Finset (Fin n))).Intersecting ∧
      (∀ B' : Finset (Finset (Fin n)),
        (B' : Set (Finset (Fin n))).Intersecting → B ⊆ B' → B' = B) ∧
      IsFamilyJunta J B ∧ I = D ∩ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEmpty : ∀ S : Finset (Finset (Fin 0)),
        (S : Set (Finset (Fin 0))).Intersecting → S = ∅ := fun S hS => by
      ext A; simp only [Finset.notMem_empty, iff_false]; intro hA
      have hA0 : A = ∅ := by ext i; exact Fin.elim0 i
      exact hS hA hA (by rw [hA0]; exact Finset.disjoint_empty_left ∅)
    exact ⟨∅, by simpa using Set.intersecting_empty, fun B' hB' _ => hEmpty B' hB',
      isFamilyJunta_iff.mpr fun _ _ _ => by simp, by simp [hEmpty I hI]⟩
  · set M := Finset.univ.sup fun i : Fin n => (downsetStar D i).card
    set J := Finset.univ.filter fun i : Fin n => (downsetStar D i).card = M
    have : Nontrivial (Finset (Fin n)) := ⟨⟨∅, {⟨0, hn⟩}, by simp⟩⟩
    obtain ⟨B, hIB, hBcard, hBint⟩ := hI.exists_card_eq
    have hBmax : ∀ B' : Finset (Finset (Fin n)),
        (B' : Set (Finset (Fin n))).Intersecting → B ⊆ B' → B' = B :=
      fun B' hB' hBB' => (hBint.is_max_iff_card_eq.mpr hBcard B' hB' hBB').symm
    have hI_eq_DB : I = D ∩ B :=
      Finset.eq_of_subset_of_card_le (Finset.subset_inter hID hIB) (by
        rw [hcard]; exact chvatal_conjecture hD Finset.inter_subset_left
          (hBint.mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
    let f : Finset (Fin n) → ℝ := fun x => 1 - indicator D x; let g := indicator B
    obtain ⟨hf_bool, hf_mono⟩ := one_sub_indicator_downset_props hD
    have hg_bool : IsBoolValued g := isBoolValued_iff.mpr fun x => by
      by_cases hx : x ∈ B <;> simp [g, indicator_apply, hx]
    have hg_mono : Monotone g := by
      rw [hg_bool.monotone_iff_isUpperSet_supportFamily, show supportFamily g = B from by
          ext x; by_cases hx : x ∈ B <;> simp [g, mem_supportFamily, indicator_apply, hx]]
      exact hBint.isUpperSet' (hBint.is_max_iff_card_eq.mpr hBcard)
    have hg_ant : IsBoolAntipodal g := isBoolAntipodal_iff.mpr fun x => by
      have hunion : B ∪ B.map ⟨compl, compl_injective⟩ = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_union_of_disjoint hBint.disjoint_map_compl, Finset.card_map, ← two_mul,
            hBcard])
      by_cases hx : x ∈ B
      · simp [g, indicator_apply, hx, show xᶜ ∉ B from hBint.compl_notMem (Finset.mem_coe.mpr hx)]
      · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with h | h
        · exact (hx h).elim
        · obtain ⟨y, hyB, hyx⟩ := Finset.mem_map.mp h
          have hxc : xᶜ ∈ B := by rwa [show xᶜ = y from by rw [← hyx]; exact compl_compl y]
          simp [g, indicator_apply, hx, hxc]
    let hne := univ_nonempty_of_antipodal hg_bool hg_ant
    set η := Finset.univ.inf' hne (inf f)
    have hη_eq : η / 4 = ((D.card : ℝ) / 2 - (M : ℝ)) / (2 : ℝ) ^ n := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (inf f)
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne
        (fun i : Fin n => (downsetStar D i).card)
      have h1 := quarter_inf_one_sub_indicator_downset hD i₀
      have h2 := quarter_inf_one_sub_indicator_downset hD i₁
      have hle1 : inf f i₀ ≤ inf f i₁ := hi₀ ▸ Finset.inf'_le (inf f) (Finset.mem_univ i₁)
      have hle2_r : ((downsetStar D i₀).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun i => (downsetStar D i).card) (Finset.mem_univ i₀)
      have hge1 : ((D.card : ℝ) / 2 - (M : ℝ)) / (2 : ℝ) ^ n ≤ (1 / 4 : ℝ) * inf f i₀ := by
        rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (two_pow_pos'' n).le
      rw [hi₁.symm] at h2; linarith
    have hcov_eq : cov f g = η / 4 := by
      rw [show f = fun x => (-1 : ℝ) * indicator D x + 1 from funext fun x => by dsimp [f]; ring,
        cov_add_const_left, cov_smul_left, cov_indicator,
        show (B.card : ℝ) / (2 : ℝ) ^ n = 1 / 2 by
          have hB2 : (2 : ℝ) * (B.card : ℝ) = (2 : ℝ) ^ n := by
            rw [Fintype.card_finset, Fintype.card_fin] at hBcard; exact_mod_cast hBcard
          field_simp [two_pow_ne_zero'' n]; linarith,
        ← hI_eq_DB, hcard, hη_eq]; ring
    have heq_crit := (antipodal_equality_iff hf_bool hf_mono hg_bool hg_mono hg_ant).mp hcov_eq
    have hg_junta : IsJunta J g := (isJunta_iff_fourierCoeff_eq_zero J g).mpr fun T hTJ => by
      by_contra hgT
      obtain ⟨i, hiT, hiJ⟩ := Finset.not_subset.mp hTJ
      have hlt_r : ((downsetStar D i).card : ℝ) < (M : ℝ) := by
        have := Finset.le_sup (f := fun j => (downsetStar D j).card) (Finset.mem_univ i)
        have : (downsetStar D i).card ≠ M := by simpa [J] using hiJ
        exact_mod_cast (show (downsetStar D i).card < M by omega)
      have hq := quarter_inf_one_sub_indicator_downset hD i
      have hdiv := div_lt_div_of_pos_right (show (D.card : ℝ) / 2 - (M : ℝ) <
        (D.card : ℝ) / 2 - ((downsetStar D i).card : ℝ) by linarith) (two_pow_pos'' n)
      have hflip_eq := heq_crit.2 T (fun h => hTJ (h ▸ Finset.empty_subset J)) hgT
      linarith [inf_le_flipEnergy_two hf_bool hf_mono hiT]
    refine ⟨B, hBint, hBmax, isFamilyJunta_iff.mpr fun x y hxy => ?_, hI_eq_DB⟩
    have hval := isJunta_iff.mp hg_junta x y hxy
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [g, indicator_apply, hx, hy] at hval ⊢

/-- When a downset $\mathcal{D}$ has at most two maximum stars ($|J| \le 2$), every maximum
intersecting subfamily $\mathcal{I} \subseteq \mathcal{D}$ is one of those stars. -/
theorem chvatal_equality_star_of_card_le_two {n : ℕ} (hn : 0 < n)
    {D I : Finset (Finset (Fin n))} (hD : IsLowerSet (D : Set (Finset (Fin n))))
    (hID : I ⊆ D) (hI : (I : Set (Finset (Fin n))).Intersecting)
    (hcard : I.card = Finset.univ.sup fun i : Fin n => (downsetStar D i).card)
    (hJ : (Finset.univ.filter fun i : Fin n =>
      (downsetStar D i).card = Finset.univ.sup fun j => (downsetStar D j).card).card ≤ 2) :
    ∃ i ∈ Finset.univ.filter (fun i : Fin n =>
        (downsetStar D i).card = Finset.univ.sup fun j => (downsetStar D j).card),
      I = downsetStar D i := by
  set M := Finset.univ.sup fun i : Fin n => (downsetStar D i).card
  set J := Finset.univ.filter fun i : Fin n => (downsetStar D i).card = M
  obtain ⟨B, hBint, hBmax, hBjunta, hI_eq⟩ := chvatal_equality_junta hD hID hI hcard
  have hJ_pos : 0 < J.card := Finset.card_pos.mpr <| by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j => (downsetStar D j).card)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hmem : ∀ x ∈ B, x ∩ J ∈ B := fun x hx =>
    (isFamilyJunta_iff.mp hBjunta x (x ∩ J) (by rw [Finset.inter_assoc, Finset.inter_self])).mp hx
  have hex_star : ∃ i ∈ J, ∀ x ∈ B, i ∈ x := by
    by_contra hno; push Not at hno
    rcases (show J.card = 1 ∨ J.card = 2 by omega) with h1 | h2
    · obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hxB, hxi₁⟩ := hno i₁ (by simp [hi₁])
      exact hBint (hmem x hxB) (hmem x hxB) (Finset.disjoint_left.mpr fun k hk _ => by
        simp only [hi₁, Finset.mem_inter, Finset.mem_singleton] at hk; exact hxi₁ (hk.2 ▸ hk.1))
    · obtain ⟨i₁, i₂, _, hi12⟩ := Finset.card_eq_two.mp h2
      obtain ⟨x₁, hx₁B, h1⟩ := hno i₁ (by simp [hi12])
      obtain ⟨x₂, hx₂B, h2⟩ := hno i₂ (by simp [hi12])
      exact hBint (hmem x₁ hx₁B) (hmem x₂ hx₂B) (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        simp only [hi12, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
        rcases hk1.2 with rfl | rfl <;> [exact h1 hk1.1; exact h2 hk2.1])
  obtain ⟨i, hiJ, hBsub⟩ := hex_star
  let Si : Finset (Finset (Fin n)) := Finset.univ.filter fun x => i ∈ x
  have hB_eq_Si : B = Si := (hBmax Si (fun _ ha _ hb hd =>
    Finset.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hBsub x hx⟩).symm
  exact ⟨i, hiJ, by rw [hI_eq, hB_eq_Si]; ext x; simp [Si, mem_downsetStar]⟩

end Papers.arxiv_2609_23595

end
end
