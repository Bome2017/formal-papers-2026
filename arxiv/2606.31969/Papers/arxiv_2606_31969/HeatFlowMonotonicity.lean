module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.Basic
public import Papers.arxiv_2606_31969.InfiniteLevelLimit

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv

/-!
# Extreme Eigenstates, Monotonicity, Convexity, Bounds, and Asymptotics of Heat Flow

This module formalizes the analytical properties of $Q_{\mathrm{A}}^+(\beta)$,
$Q_{\mathrm{A}}^-(\beta)$, and $\bar Q_{\mathrm{A}}(\beta)$ in Section 3 of Joye and Merkli,
*The contact temperature of
arbitrary quantum states* (`arXiv:2606.31969v1`):

- Extreme eigenstates $|\psi_1\rangle\langle\psi_1|$ and $|\psi_d\rangle\langle\psi_d|$,
  non-extremal population vectors, and strict signs of extreme heat flows.
- Alternating higher derivatives $(-1)^n \partial_\beta^n Q_{\mathrm{A}}^+(\beta) > 0$, strict
  decrease of $Q_{\mathrm{A}}^+$, $Q_{\mathrm{A}}^-$, and $\bar Q_{\mathrm{A}}$, convexity of
  $Q_{\mathrm{A}}^+$, and concavity of $Q_{\mathrm{A}}^-$.
- Column-stochasticity of $G^\pm(\beta)$, uniform bound
  $|\bar Q_{\mathrm{A}}(\beta)| \le \varepsilon_{d-1} - \varepsilon_0$, and $\beta \to \pm\infty$
  asymptotic limits.

## Source correspondence

Corresponds to Section 3 of
`arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### 1. Extreme Eigenstates and Non-Extremal Population Vectors -/

section ExtremeStates

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma gap_ite_nonneg {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) (m k : Fin d) :
    0 ≤ if m < k then ε k - ε m else 0 := by
  by_cases hmk : m < k
  · rw [ite_eq_left hmk]; exact (sub_pos.mpr (hε hmk)).le
  · simp [hmk]

private lemma entry_eq_zero_of_posSemidef_diag_zero {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) {i j : Fin d} (_hij : i ≠ j) (hii : ρ i i = 0) : ρ i j = 0 := by
  by_contra hne
  have hns : 0 < Complex.normSq (ρ i j) := Complex.normSq_pos.mpr hne
  set t : ℝ := ((ρ j j).re + 1) / (2 * Complex.normSq (ρ i j))
  set c : ℂ := -(t : ℂ) * ρ i j
  let v : Fin d → ℂ := Pi.single i c + Pi.single j 1
  have hpos := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 v)).1
  have hji : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
  have hdot : ∀ (m : Fin d) (z : ℂ) (w : Fin d → ℂ),
      (fun k ↦ star (Pi.single m z k)) ⬝ᵥ w = star z * w m := fun m z w ↦ by
    rw [dotProduct, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Pi.single_eq_of_ne hkm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hmv : star v ⬝ᵥ ρ.mulVec v = star c * (c * ρ i i + ρ i j) + (c * ρ j i + ρ j j) := by
    simp only [v, star_add, Pi.star_def, Matrix.mulVec_add, Matrix.mulVec_single_one,
      dotProduct_add, add_dotProduct]
    have hmul_c : ρ.mulVec (Pi.single i c) = c • ρ.mulVec (Pi.single i 1) := by simp
    rw [hmul_c, Matrix.mulVec_single_one, hdot i c, hdot i c, hdot j 1, hdot j 1]
    simp [Pi.smul_apply, smul_eq_mul]; ring
  have hre : (star v ⬝ᵥ ρ.mulVec v).re = -1 := by
    rw [hmv, hii, mul_zero, zero_add, hji]
    have hc : star c * ρ i j + c * star (ρ i j) =
        ((-2 * t * Complex.normSq (ρ i j) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c, Complex.normSq_apply] <;> ring
    rw [← add_assoc, hc, Complex.add_re, Complex.ofReal_re]; dsimp [t]; field_simp [hns.ne']; ring
  linarith

/-- A density matrix equals `eigenstateDensity j₀` iff its population in state `j₀` equals $1$. -/
theorem eq_eigenstateDensity_iff_population_eq_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (j₀ : Fin d) :
    ρ = eigenstateDensity j₀ ↔ population ρ j₀ = 1 := by
  refine ⟨fun h ↦ by subst h; simp [population_apply, eigenstateDensity_apply], fun hpj₀ ↦ ?_⟩
  have hnonneg : ∀ j, 0 ≤ population ρ j := population_nonneg hρ.posSemidef
  have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, population ρ j = 0 := by
    linarith [Finset.add_sum_erase Finset.univ (population ρ) (Finset.mem_univ j₀),
      sum_population_eq_one hρ]
  have hpop_zero : ∀ j ≠ j₀, population ρ j = 0 := fun j hj ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hsum_erase j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hdiag_im : ∀ j : Fin d, (ρ j j).im = 0 := fun j ↦
    Complex.conj_eq_iff_im.mp (by simpa using hρ.isHermitian.apply j j)
  have hdiag : ∀ j : Fin d, ρ j j = if j = j₀ then 1 else 0 := fun j ↦ by
    apply Complex.ext
    · by_cases hj : j = j₀
      · subst hj; simpa [population_apply] using hpj₀
      · simpa [hj, population_apply] using hpop_zero j hj
    · by_cases hj : j = j₀ <;> simp [hj, hdiag_im]
  refine Matrix.ext fun i j ↦ ?_
  rw [eigenstateDensity_apply]
  by_cases hij : i = j
  · subst hij; simpa using hdiag i
  · simp only [show ¬(i = j₀ ∧ j = j₀) from fun h ↦ hij (h.1.trans h.2.symm), ↓reduceIte]
    by_cases hi : i = j₀
    · have hj : j ≠ j₀ := fun h ↦ hij (hi.trans h.symm)
      have hji : ρ j i = 0 := entry_eq_zero_of_posSemidef_diag_zero hρ.posSemidef (Ne.symm hij)
        (by rw [hdiag j, ite_eq_right hj])
      rw [(hρ.isHermitian.apply i j).symm, hji, star_zero]
    · exact entry_eq_zero_of_posSemidef_diag_zero hρ.posSemidef hij
        (by rw [hdiag i, ite_eq_right hi])

/-- Non-extremal probability vectors $p \in \Delta_{d-1}$ with $p_0 < 1$ and $p_{d-1} < 1$. -/
def IsNonExtremalPopulations {d : ℕ} [NeZero d] (p : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ p 0 < 1 ∧ p (lastIdx d) < 1

/-- Definitional expansion of `IsNonExtremalPopulations`. -/
theorem isNonExtremalPopulations_def {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    IsNonExtremalPopulations p =
      ((∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ p 0 < 1 ∧ p (lastIdx d) < 1) := by rfl

/-- Characterization of `IsNonExtremalPopulations`. -/
@[simp, grind =]
theorem isNonExtremalPopulations_iff {d : ℕ} [NeZero d] {p : Fin d → ℝ} :
    IsNonExtremalPopulations p ↔
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ p 0 < 1 ∧ p (lastIdx d) < 1 := by rfl

/-- `population ρ` is non-extremal iff $\rho$ is neither `eigenstateDensity 0` nor
`eigenstateDensity (lastIdx d)`. -/
theorem isNonExtremalPopulations_population_iff {d : ℕ} [NeZero d]
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsNonExtremalPopulations (population ρ) ↔
      ρ ≠ eigenstateDensity 0 ∧ ρ ≠ eigenstateDensity (lastIdx d) := by
  rw [isNonExtremalPopulations_iff, ne_eq, eq_eigenstateDensity_iff_population_eq_one hρ 0,
    ne_eq, eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx d)]
  have h0 := population_nonneg hρ.posSemidef; have hsum := sum_population_eq_one hρ
  have hle : ∀ j₀ : Fin d, population ρ j₀ ≤ 1 := fun j₀ ↦ by
    have h := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ j₀); linarith
  exact ⟨fun h ↦ ⟨h.2.2.1.ne, h.2.2.2.ne⟩,
    fun h ↦ ⟨h0, hsum, lt_of_le_of_ne (hle 0) h.1, lt_of_le_of_ne (hle (lastIdx d)) h.2⟩⟩

/-- Any non-extremal probability vector has a strictly positive entry below `lastIdx d`. -/
theorem exists_lt_last_pos_of_isNonExtremalPopulations {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : IsNonExtremalPopulations p) : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j := by
  rcases hp with ⟨hp0, hsum, _, hlast⟩
  by_contra! hzero
  have h1 : ∑ j ∈ Finset.univ.erase (lastIdx d), p j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ le_antisymm
      (hzero j (by
        have hjne : j.1 ≠ d - 1 := fun h ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext (h.trans (val_lastIdx d).symm))
        have hjlt := j.isLt; omega)) (hp0 j)
  linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastIdx d))]

/-- Any non-extremal probability vector has a strictly positive entry above index `0`. -/
theorem exists_pos_idx_pos_of_isNonExtremalPopulations {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : IsNonExtremalPopulations p) : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j := by
  rcases hp with ⟨hp0, hsum, hfirst, _⟩
  by_contra! hzero
  have h1 : ∑ j ∈ Finset.univ.erase 0, p j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ le_antisymm
      (hzero j (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))) (hp0 j)
  linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ (0 : Fin d))]

private lemma card_gt_zero_fin {d : ℕ} [NeZero d] :
    (∑ j : Fin d, if (0 : Fin d) < j then (1 : ℝ) else 0) = (d - 1 : ℝ) := by
  have h1 : (∑ j : Fin d, ((if j = 0 then (1 : ℝ) else 0) + if 0 < j then 1 else 0)) = d := by
    have hpt : ∀ j : Fin d, ((if j = 0 then (1 : ℝ) else 0) + if 0 < j then 1 else 0) = 1 :=
      fun j ↦ by
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, Fin.pos_iff_ne_zero.mpr hj]
    simp [hpt]
  rw [Finset.sum_add_distrib] at h1
  linarith [show (∑ x : Fin d, if x = 0 then (1 : ℝ) else 0) = 1 by simp]

/-- Explicit upper heat flow for the ground state `eigenstateDensity 0`. -/
theorem upperHeatFlow_eigenstateDensity_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε (population (eigenstateDensity 0)) β =
      ∑ k : Fin d, if 0 < k then
        (Real.exp (-β * (ε k - ε 0)) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 := by
  rw [upperHeatFlow_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < k
  · rw [ite_eq_left hk, Finset.sum_eq_single 0]
    · simp [hk, hk.ne', population_apply, eigenstateDensity_apply]
    · intro j _ hj0
      by_cases hjk : j < k <;> simp [hjk, hj0, hk.ne', population_apply, eigenstateDensity_apply]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦
      ite_eq_right fun hjk ↦ hk (lt_of_le_of_lt (Fin.zero_le j) hjk)

/-- Constant lower heat flow for the ground state `eigenstateDensity 0`:
$Q_{\mathrm{A}}^-(\beta) = \frac{1}{d} \sum_{l} (\varepsilon_l - \varepsilon_0)$. -/
theorem lowerHeatFlow_eigenstateDensity_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    lowerHeatFlow ε (population (eigenstateDensity 0)) β =
      (d : ℝ)⁻¹ * ∑ l : Fin d, (ε l - ε 0) := by
  rw [lowerHeatFlow_def, Finset.sum_eq_single 0]
  · have hd_pos := NeZero.pos d
    have hsum_l : (∑ m : Fin d, if (0 : Fin d) < m then (ε 0 - ε m) else 0) =
        -(∑ l : Fin d, (ε l - ε 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : (0 : Fin d) < m
      · rw [ite_eq_left hm]; ring
      · obtain rfl : m = 0 := le_antisymm (not_lt.mp hm) (Fin.zero_le m); simp
    have hj_term : ∀ j : Fin d, (if (0 : Fin d) < j then
        ((Real.exp (-β * (ε 0 - ε j)) * population (eigenstateDensity 0) j -
          population (eigenstateDensity 0) 0) /
          (((d - (0 : Fin d).1 : ℕ) : ℝ) * ((d - 1 - (0 : Fin d).1 : ℕ) : ℝ))) *
          ∑ m : Fin d, if (0 : Fin d) < m then (ε 0 - ε m) else 0 else 0) =
        (if (0 : Fin d) < j then (1 : ℝ) else 0) *
          ((∑ l : Fin d, (ε l - ε 0)) / ((d : ℝ) * (d - 1 : ℝ))) := fun j ↦ by
      by_cases hj : (0 : Fin d) < j
      · rw [ite_eq_left hj, ite_eq_left hj, hsum_l]
        have hp00 : population (eigenstateDensity (0 : Fin d)) 0 = 1 := by
          rw [population_apply, eigenstateDensity_apply]
          split_ifs with h
          · simp
          · exact (h ⟨rfl, rfl⟩).elim
        have hp0j : population (eigenstateDensity (0 : Fin d)) j = 0 := by
          rw [population_apply, eigenstateDensity_apply]
          split_ifs with h
          · exact (hj.ne' h.1).elim
          · simp
        rw [hp00, hp0j]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_sub hd_pos, Nat.cast_one]
        ring
      · simp [hj]
    simp_rw [hj_term, ← Finset.sum_mul, card_gt_zero_fin]
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hd1' : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd1)
      field_simp [hd0, hd1']
  · intro k _ hk0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkj : k < j
    · simp [hkj, hk0, (lt_of_le_of_lt (Fin.zero_le k) hkj).ne',
        population_apply, eigenstateDensity_apply]
    · simp [hkj]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Strict positivity of the extended heat flow for the ground state when $d \ge 2$. -/
theorem extendedHeatFlow_eigenstateDensity_zero_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) (β : ℝ) :
    0 < extendedHeatFlow ε (population (eigenstateDensity 0)) β := by
  let j₁ : Fin d := ⟨1, by omega⟩
  have hj₁ : (0 : Fin d) < j₁ := Fin.lt_def.mpr Nat.zero_lt_one
  by_cases hβ : 0 < β
  · rw [extendedHeatFlow_of_pos _ _ hβ, upperHeatFlow_eigenstateDensity_zero]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
    · by_cases hk : 0 < k
      · rw [ite_eq_left hk]
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))
          (Finset.sum_nonneg fun m _ ↦ gap_ite_nonneg hε m k)
      · simp [hk]
    · rw [ite_eq_left hj₁]
      refine mul_pos (div_pos (Real.exp_pos _) (by simp [j₁])) ?_
      exact Finset.sum_pos' (fun m _ ↦ gap_ite_nonneg hε m j₁)
        ⟨0, Finset.mem_univ 0, by rw [ite_eq_left hj₁]; exact sub_pos.mpr (hε hj₁)⟩
  · rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ), lowerHeatFlow_eigenstateDensity_zero]
    exact mul_pos (inv_pos.mpr (by positivity))
      (Finset.sum_pos' (fun l _ ↦ sub_nonneg.mpr (hε.monotone (Fin.zero_le l)))
        ⟨j₁, Finset.mem_univ j₁, sub_pos.mpr (hε hj₁)⟩)

/-- Ground-state asymptotic heat flow: $\lim_{\beta \to +\infty} \bar Q_{\mathrm{A}}(\beta) = 0$. -/
theorem tendsto_extendedHeatFlow_eigenstateDensity_zero_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    Tendsto (extendedHeatFlow ε (population (eigenstateDensity 0))) atTop (𝓝 0) := by
  have hev : ∀ᶠ β : ℝ in atTop,
      extendedHeatFlow ε (population (eigenstateDensity 0)) β =
        upperHeatFlow ε (population (eigenstateDensity 0)) β :=
    (eventually_gt_atTop 0).mono fun β hβ ↦ extendedHeatFlow_of_pos _ _ hβ
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [funext (upperHeatFlow_eigenstateDensity_zero ε)]
  simpa using tendsto_finset_sum_nhds Finset.univ (g := fun _ ↦ 0) fun k _ ↦ by
    by_cases hk : (0 : Fin d) < k
    · simp_rw [ite_eq_left hk]
      have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε k - ε 0))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr (hε hk)))
            tendsto_id).congr fun β ↦ by dsimp; ring)
      simpa using (hexp.div_const _).mul_const _
    · simp_rw [ite_eq_right hk]; exact tendsto_const_nhds

private lemma revVec_population_eigenstateDensity_lastIdx {d : ℕ} [NeZero d] :
    revVec (population (eigenstateDensity (lastIdx d))) = population (eigenstateDensity 0) := by
  ext j
  have hrev : Fin.rev j = lastIdx d ↔ j = 0 := by
    constructor
    · intro h; ext; have hv := congrArg Fin.val h
      simp only [Fin.val_rev, val_lastIdx, Fin.val_zero] at hv ⊢
      have hj := j.isLt; omega
    · rintro rfl; ext; simp only [Fin.val_rev, Fin.val_zero, val_lastIdx]
  simp [revVec_apply, population_apply, eigenstateDensity_apply, hrev]

/-- Constant upper heat flow for `eigenstateDensity (lastIdx d)`:
$Q_{\mathrm{A}}^+(\beta) = -\frac{1}{d} \sum_{l} (\varepsilon_{d-1} - \varepsilon_l)$. -/
theorem upperHeatFlow_eigenstateDensity_lastIdx {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε (population (eigenstateDensity (lastIdx d))) β =
      -(d : ℝ)⁻¹ * ∑ l : Fin d, (ε (lastIdx d) - ε l) := by
  have hsym := lowerHeatFlow_eq_neg_upperHeatFlow_revNeg (revNeg ε)
    (population (eigenstateDensity 0)) (-β)
  have hrevNeg : revNeg (revNeg ε) = ε := by ext j; simp [revNeg_apply]
  have hrev0 : revVec (population (eigenstateDensity (0 : Fin d))) =
      population (eigenstateDensity (lastIdx d)) := by
    rw [← revVec_population_eigenstateDensity_lastIdx]
    ext j; simp [revVec_apply]
  rw [hrevNeg, neg_neg, hrev0, lowerHeatFlow_eigenstateDensity_zero] at hsym
  have hsum : (∑ l : Fin d, (revNeg ε l - revNeg ε 0)) = ∑ l : Fin d, (ε (lastIdx d) - ε l) := by
    have h0 : Fin.rev (0 : Fin d) = lastIdx d := by
      ext; simp only [Fin.val_rev, Fin.val_zero, val_lastIdx]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ by
      simp [Fin.revPerm_apply, revNeg_apply, h0]; ring
  rw [hsum] at hsym; linarith

/-- Strict negativity of `extendedHeatFlow` for `eigenstateDensity (lastIdx d)` when $d \ge 2$. -/
theorem extendedHeatFlow_eigenstateDensity_lastIdx_neg {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) (β : ℝ) :
    extendedHeatFlow ε (population (eigenstateDensity (lastIdx d))) β < 0 := by
  by_cases hβ : 0 < β
  · rw [extendedHeatFlow_of_pos _ _ hβ, upperHeatFlow_eigenstateDensity_lastIdx]
    have hpos : 0 < (d : ℝ)⁻¹ * ∑ l : Fin d, (ε (lastIdx d) - ε l) :=
      mul_pos (inv_pos.mpr (by positivity))
        (Finset.sum_pos' (fun l _ ↦ sub_nonneg.mpr (hε.monotone
          (Fin.le_iff_val_le_val.mpr (by have hl := l.isLt; simp only [val_lastIdx]; omega))))
          ⟨0, Finset.mem_univ 0, sub_pos.mpr (hε (Fin.lt_def.mpr (by simp [val_lastIdx]; omega)))⟩)
    linarith
  · rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ), lowerHeatFlow_eq_neg_upperHeatFlow_revNeg,
      revVec_population_eigenstateDensity_lastIdx]
    by_cases hβ0 : β = 0
    · subst hβ0; rw [neg_zero]
      have h0 := extendedHeatFlow_eigenstateDensity_zero_pos hd (strictMono_revNeg hε) 0
      rw [extendedHeatFlow_of_nonpos _ _ le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero] at h0
      linarith
    · have hpos : 0 < -β := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hβ) hβ0)
      have h0 := extendedHeatFlow_eigenstateDensity_zero_pos hd (strictMono_revNeg hε) (-β)
      rw [extendedHeatFlow_of_pos _ _ hpos] at h0; linarith

/-- Highest-state asymptotic heat flow: $\lim_{\beta \to -\infty} \bar Q_{\mathrm{A}}(\beta) =
0$. -/
theorem tendsto_extendedHeatFlow_eigenstateDensity_lastIdx_atBot {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    Tendsto (extendedHeatFlow ε (population (eigenstateDensity (lastIdx d)))) atBot (𝓝 0) := by
  have hev : ∀ᶠ β : ℝ in atBot,
      extendedHeatFlow ε (population (eigenstateDensity (lastIdx d))) β =
        -extendedHeatFlow (revNeg ε) (population (eigenstateDensity 0)) (-β) := by
    refine (eventually_lt_atBot 0).mono fun β hβ ↦ ?_
    rw [extendedHeatFlow_of_nonpos _ _ hβ.le, lowerHeatFlow_eq_neg_upperHeatFlow_revNeg,
      revVec_population_eigenstateDensity_lastIdx, extendedHeatFlow_of_pos _ _ (neg_pos.mpr hβ)]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa using ((tendsto_extendedHeatFlow_eigenstateDensity_zero_atTop
    (strictMono_revNeg hε)).comp tendsto_neg_atBot_atTop).neg

end ExtremeStates

/-! ### 2. Alternating Derivatives, Monotonicity, Convexity/Concavity, Bounds, and Asymptotics -/

section MonotonicityAndBounds

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_exp_neg_mul (a β : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x * a)) (-a * Real.exp (-β * a)) β := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * a) (1 * (-a)) β :=
    ((hasDerivAt_id' β).mul_const (-a)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; ring)
  rw [one_mul] at h1
  convert h1.exp using 1; ring

/-- Explicit formula for the $n$-th derivative ($n \ge 1$) of `upperHeatFlow ε p`. -/
theorem iteratedDeriv_upperHeatFlow {d : ℕ} (ε p : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    iteratedDeriv n (upperHeatFlow ε p) β =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        (((-(ε k - ε j)) ^ n * Real.exp (-β * (ε k - ε j)) * p j) /
          ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing β with
  | zero =>
    rw [iteratedDeriv_one, funext (upperHeatFlow_def ε p)]
    refine (hasDerivAt_finset_sum_real Finset.univ fun k _ ↦
      hasDerivAt_finset_sum_real Finset.univ fun j _ ↦ ?_).deriv
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, zero_add, pow_one]
      exact ((((hasDerivAt_exp_neg_mul (ε k - ε j) β).mul_const (p j)).sub_const
        (p k)).div_const ((k.1 + 1 : ℝ) * (k.1 : ℝ))).mul_const
        (∑ l : Fin d, if l < k then (ε k - ε l) else 0)
    · simp only [hjk, ↓reduceIte]; exact hasDerivAt_const β 0
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedDeriv_succ, funext ih]
    refine (hasDerivAt_finset_sum_real Finset.univ fun k _ ↦
      hasDerivAt_finset_sum_real Finset.univ fun j _ ↦ ?_).deriv
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      convert (((((hasDerivAt_exp_neg_mul (ε k - ε j) β).const_mul
        ((-(ε k - ε j)) ^ (m + 1))).mul_const (p j)).div_const
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))).mul_const
        (∑ l : Fin d, if l < k then (ε k - ε l) else 0)) using 1
      rw [pow_succ]; ring
    · simp only [hjk, ↓reduceIte]; exact hasDerivAt_const β 0

/-- Alternating higher-derivative sign $(-1)^n \partial_\beta^n Q_{\mathrm{A}}^+(\beta) > 0$ for
every $n \ge 1$ when $p \ge 0$ has a positive entry below the top energy level. -/
theorem alternating_iteratedDeriv_upperHeatFlow_pos {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n (upperHeatFlow ε p) β := by
  obtain ⟨j₀, hj₀_lt, hpj₀⟩ := hpos
  have : NeZero d := ⟨by omega⟩
  rw [iteratedDeriv_upperHeatFlow ε p hn β, Finset.mul_sum]
  have hterm : ∀ k j : Fin d, j < k →
      (-1 : ℝ) ^ n * ((((-(ε k - ε j)) ^ n * Real.exp (-β * (ε k - ε j)) * p j) /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0) =
      (((ε k - ε j) ^ n * Real.exp (-β * (ε k - ε j)) * p j) /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0 :=
    fun k j _ ↦ by
      have hp : (-1 : ℝ) ^ n * (-(ε k - ε j)) ^ n = (ε k - ε j) ^ n := by
        rw [← mul_pow]; congr 1; ring
      calc (-1 : ℝ) ^ n * _
        _ = (((-1 : ℝ) ^ n * (-(ε k - ε j)) ^ n * Real.exp (-β * (ε k - ε j)) * p j) /
            ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0 := by ring
        _ = _ := by rw [hp]
  have hcell : ∀ k j : Fin d, 0 ≤ (-1 : ℝ) ^ n * (if j < k then
      (((-(ε k - ε j)) ^ n * Real.exp (-β * (ε k - ε j)) * p j) /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0) :=
    fun k j ↦ by
      by_cases hjk : j < k
      · rw [ite_eq_left hjk, hterm k j hjk]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
          (pow_nonneg (sub_pos.mpr (hε hjk)).le n) (Real.exp_pos _).le) (hp0 j)) (by positivity))
          (Finset.sum_nonneg fun m _ ↦ gap_ite_nonneg hε m k)
      · simp [hjk]
  have hj₀_last : j₀ < lastIdx d := Fin.lt_def.mpr (by simp only [val_lastIdx]; omega)
  refine Finset.sum_pos' (fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_nonneg fun j _ ↦ hcell k j)
    ⟨lastIdx d, Finset.mem_univ _, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_pos' (fun j _ ↦ hcell (lastIdx d) j) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  rw [ite_eq_left hj₀_last, hterm (lastIdx d) j₀ hj₀_last]
  have hk_pos : 0 < ((lastIdx d).1 : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hj₀_last))
  exact mul_pos (div_pos (mul_pos (mul_pos (pow_pos (sub_pos.mpr (hε hj₀_last)) n)
    (Real.exp_pos _)) hpj₀) (by positivity))
    (Finset.sum_pos' (fun m _ ↦ gap_ite_nonneg hε m (lastIdx d))
      ⟨j₀, Finset.mem_univ j₀, by rw [ite_eq_left hj₀_last]; exact sub_pos.mpr (hε hj₀_last)⟩)

/-- Strict negativity of $\partial_\beta Q_{\mathrm{A}}^+(\beta)$ across all
$\beta \in \mathbb{R}$. -/
theorem deriv_upperHeatFlow_neg {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j) (β : ℝ) :
    deriv (upperHeatFlow ε p) β < 0 := by
  have h := alternating_iteratedDeriv_upperHeatFlow_pos hε hp0 hpos le_rfl β
  rw [pow_one, iteratedDeriv_one] at h; linarith

/-- Strict decrease of $\beta \mapsto Q_{\mathrm{A}}^+(\beta)$ on $\mathbb{R}$. -/
theorem strictAnti_upperHeatFlow {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j) :
    StrictAnti (upperHeatFlow ε p) := by
  rw [← strictAntiOn_univ]
  exact strictAntiOn_of_deriv_neg convex_univ (analyticOnNhd_upperHeatFlow ε p).continuousOn
    fun β _ ↦ deriv_upperHeatFlow_neg hε hp0 hpos β

private lemma differentiable_deriv_upperHeatFlow {d : ℕ} (ε p : Fin d → ℝ) :
    Differentiable ℝ (deriv (upperHeatFlow ε p)) := by
  rw [show deriv (upperHeatFlow ε p) = iteratedDeriv 1 (upperHeatFlow ε p) from
    iteratedDeriv_one.symm, funext (iteratedDeriv_upperHeatFlow ε p le_rfl)]
  intro β
  refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]; fun_prop
  · simp only [hjk, ↓reduceIte]; exact differentiableAt_const 0

/-- Convexity of $\beta \mapsto Q_{\mathrm{A}}^+(\beta)$ on $\mathbb{R}$. -/
theorem convexOn_upperHeatFlow {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j) :
    ConvexOn ℝ Set.univ (upperHeatFlow ε p) := by
  have hdiff1 : DifferentiableOn ℝ (upperHeatFlow ε p) Set.univ := fun β hβ ↦
    (analyticOnNhd_upperHeatFlow ε p β hβ).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg' convex_univ hdiff1
    (differentiable_deriv_upperHeatFlow ε p).differentiableOn fun β _ ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  have h2 := alternating_iteratedDeriv_upperHeatFlow_pos hε hp0 hpos (by norm_num : 1 ≤ 2) β
  linarith [show (-1 : ℝ) ^ 2 = 1 by norm_num]

/-- Strict negativity of $\partial_\beta Q_{\mathrm{A}}^-(\beta)$ across all
$\beta \in \mathbb{R}$. -/
theorem deriv_lowerHeatFlow_neg {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) (β : ℝ) :
    deriv (lowerHeatFlow ε p) β < 0 := by
  obtain ⟨j₀, hj₀, hpj₀⟩ := hpos
  have hp0_rev : ∀ j, 0 ≤ revVec p j := fun j ↦ by simpa [revVec_apply] using hp0 (Fin.rev j)
  have hrev_pos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < revVec p j :=
    ⟨Fin.rev j₀, by simp only [Fin.val_rev]; have hj := j₀.isLt; omega,
      by simpa [revVec_apply] using hpj₀⟩
  have hd : HasDerivAt (lowerHeatFlow ε p)
      (deriv (upperHeatFlow (revNeg ε) (revVec p)) (-β)) β := by
    rw [funext (lowerHeatFlow_eq_neg_upperHeatFlow_revNeg ε p)]
    have h1 := ((analyticOnNhd_upperHeatFlow (revNeg ε) (revVec p)) (-β)
      (Set.mem_univ _)).differentiableAt.hasDerivAt
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (1 * (-1)) β :=
      ((hasDerivAt_id' β).mul_const (-1)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have h2 : HasDerivAt (fun x ↦ -upperHeatFlow (revNeg ε) (revVec p) (-x))
        ((deriv (upperHeatFlow (revNeg ε) (revVec p)) (-β) * (1 * -1)) * -1) β :=
      ((h1.comp β hneg).mul_const (-1)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    convert h2 using 1; ring
  rw [hd.deriv]
  exact deriv_upperHeatFlow_neg (strictMono_revNeg hε) hp0_rev hrev_pos (-β)

/-- Strict decrease of $\beta \mapsto Q_{\mathrm{A}}^-(\beta)$ on $\mathbb{R}$. -/
theorem strictAnti_lowerHeatFlow {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    StrictAnti (lowerHeatFlow ε p) := by
  rw [← strictAntiOn_univ]
  exact strictAntiOn_of_deriv_neg convex_univ (analyticOnNhd_lowerHeatFlow ε p).continuousOn
    fun β _ ↦ deriv_lowerHeatFlow_neg hε hp0 hpos β

/-- Concavity of $\beta \mapsto Q_{\mathrm{A}}^-(\beta)$ on $\mathbb{R}$. -/
theorem concaveOn_lowerHeatFlow {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    ConcaveOn ℝ Set.univ (lowerHeatFlow ε p) := by
  obtain ⟨j₀, hj₀, hpj₀⟩ := hpos
  have hp0_rev : ∀ j, 0 ≤ revVec p j := fun j ↦ by simpa [revVec_apply] using hp0 (Fin.rev j)
  have hrev_pos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < revVec p j :=
    ⟨Fin.rev j₀, by simp only [Fin.val_rev]; have hj := j₀.isLt; omega,
      by simpa [revVec_apply] using hpj₀⟩
  have hconv := convexOn_upperHeatFlow (strictMono_revNeg hε) hp0_rev hrev_pos
  have hcomp : ConvexOn ℝ Set.univ (fun β ↦ upperHeatFlow (revNeg ε) (revVec p) (-β)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h1 := hconv.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      have harg : -(a • x + b • y) = a • -x + b • -y := by simp only [smul_eq_mul]; ring
      simpa only [harg] using h1⟩
  convert hcomp.neg using 1
  exact funext (lowerHeatFlow_eq_neg_upperHeatFlow_revNeg ε p)

/-- Strict decrease of $\beta \mapsto \bar Q_{\mathrm{A}}(\beta)$ across all of $\mathbb{R}$ when
$p \ge 0$ has positive mass both above $0$ and below $d - 1$. -/
theorem strictAnti_extendedHeatFlow {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    StrictAnti (extendedHeatFlow ε p) := by
  have hup := strictAnti_upperHeatFlow hε hp0 hlt
  have hlo := strictAnti_lowerHeatFlow hε hp0 hgt
  intro a b hab
  by_cases hb : b ≤ 0
  · rw [extendedHeatFlow_of_nonpos _ _ (hab.le.trans hb), extendedHeatFlow_of_nonpos _ _ hb]
    exact hlo hab
  · have hb' : 0 < b := not_le.mp hb
    by_cases ha : 0 < a
    · rw [extendedHeatFlow_of_pos _ _ ha, extendedHeatFlow_of_pos _ _ hb']
      exact hup hab
    · rw [extendedHeatFlow_of_pos _ _ hb', extendedHeatFlow_of_nonpos _ _ (not_lt.mp ha)]
      calc upperHeatFlow ε p b < upperHeatFlow ε p 0 := hup hb'
        _ = lowerHeatFlow ε p 0 := upperHeatFlow_zero_eq_lowerHeatFlow_zero ε p
        _ ≤ lowerHeatFlow ε p a := hlo.antitone (not_lt.mp ha)

private lemma sum_range_sub_nat (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (g i - g (i + 1)) = g 0 - g k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Column-stochasticity of `upperTransitionMatrix`: $\sum_{j} G^+_{jj'}(\beta) = 1$. -/
theorem sum_col_upperTransitionMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j' : Fin d) :
    ∑ j : Fin d, upperTransitionMatrix ε β j j' = 1 := by
  simp_rw [upperTransitionMatrix_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hconst : ∑ _j : Fin d, (d : ℝ)⁻¹ * Real.exp (-β * ε (lastIdx d)) =
      Real.exp (-β * ε (lastIdx d)) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp [Finset.sum_const, hd0]
  rw [hconst, Finset.sum_comm]
  have hcount : ∀ s : Fin d, (∑ j : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) =
      if h : j'.1 ≤ s.1 ∧ s.1 + 1 < d then
        Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩) else 0 := fun s ↦ by
    by_cases hs : j'.1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left hs]
      have hj : ∀ j : Fin d, (if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) =
          (if j.1 < s.1 + 1 then (1 : ℝ) else 0) *
            (((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, hs.2⟩))) :=
        fun j ↦ by
          have heqv : ((max j j').1 ≤ s.1 ∧ s.1 + 1 < d) ↔ j.1 < s.1 + 1 := by
            simp only [Fin.val_max, max_le_iff, hs.1, hs.2, and_true]; omega
          by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
          · rw [dite_eq_left h, ite_eq_left (heqv.mp h), one_mul]
          · rw [dite_eq_right h, ite_eq_right (mt heqv.mpr h), zero_mul]
      simp_rw [hj, ← Finset.sum_mul]
      have hcard : (∑ j : Fin d, if j.1 < s.1 + 1 then (1 : ℝ) else 0) = (s.1 + 1 : ℝ) := by
        rw [← Finset.sum_filter]
        have hbij : (∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < s.1 + 1), (1 : ℝ)) =
            ∑ _n ∈ Finset.range (s.1 + 1), (1 : ℝ) :=
          Finset.sum_bij' (fun j _ ↦ j.1)
            (fun n hn ↦ ⟨n, lt_trans (Finset.mem_range.mp hn) hs.2⟩)
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩)
            (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
      have hs0 : (s.1 + 1 : ℝ) ≠ 0 := by positivity
      rw [hcard, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    · rw [dite_eq_right hs]
      refine Finset.sum_eq_zero fun j _ ↦ dite_eq_right fun h ↦ hs ⟨?_, h.2⟩
      exact le_trans (Fin.le_iff_val_le_val.mp (le_max_right j j')) h.1
  simp_rw [hcount]
  let g : ℕ → ℝ := fun i ↦ if h : j'.1 + i < d then Real.exp (-β * ε ⟨j'.1 + i, h⟩) else 0
  have htel : (∑ s : Fin d, if h : j'.1 ≤ s.1 ∧ s.1 + 1 < d then
      Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩) else 0) =
      ∑ i ∈ Finset.range (d - 1 - j'.1), (g i - g (i + 1)) := by
    have hdite : ∀ s : Fin d, (if h : j'.1 ≤ s.1 ∧ s.1 + 1 < d then
        Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩) else 0) =
        if j'.1 ≤ s.1 ∧ s.1 + 1 < d then g (s.1 - j'.1) - g (s.1 - j'.1 + 1) else 0 :=
      fun s ↦ by
        by_cases h : j'.1 ≤ s.1 ∧ s.1 + 1 < d
        · rw [dite_eq_left h, ite_eq_left h]
          have h1 : j'.1 + (s.1 - j'.1) = s.1 := Nat.add_sub_of_le h.1
          have h2 : j'.1 + (s.1 - j'.1 + 1) = s.1 + 1 := by omega
          simp only [g, h1, h2, s.isLt, h.2, ↓reduceDIte]
        · rw [dite_eq_right h, ite_eq_right h]
    simp_rw [hdite, ← Finset.sum_filter]
    exact Finset.sum_bij' (fun s _ ↦ s.1 - j'.1)
      (fun i hi ↦ ⟨j'.1 + i, by have h1 := Finset.mem_range.mp hi; have h2 := j'.isLt; omega⟩)
      (fun s hs ↦ Finset.mem_range.mpr (by have h := (Finset.mem_filter.mp hs).2; omega))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.le_add_right _ _,
        by dsimp; have h1 := Finset.mem_range.mp hi; have h2 := j'.isLt; omega⟩⟩)
      (fun s hs ↦ Fin.ext (Nat.add_sub_of_le (Finset.mem_filter.mp hs).2.1))
      (fun i _ ↦ Nat.add_sub_cancel_left j'.1 i) (fun _ _ ↦ rfl)
  rw [htel, sum_range_sub_nat]
  have hd_pos := NeZero.pos d
  have htop_eq : j'.1 + (d - 1 - j'.1) = d - 1 := by have h := j'.isLt; omega
  rw [show g 0 = Real.exp (-β * ε j') by simp [g, j'.isLt],
    show g (d - 1 - j'.1) = Real.exp (-β * ε (lastIdx d)) by
      simp [g, htop_eq, Nat.sub_lt hd_pos Nat.one_pos, lastIdx_def],
    sub_add_cancel, ← Real.exp_add, show β * ε j' + -β * ε j' = 0 by ring, Real.exp_zero]

/-- Column-stochasticity of `lowerTransitionMatrix`: $\sum_{j} G^-_{jj'}(\beta) = 1$. -/
theorem sum_col_lowerTransitionMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j' : Fin d) :
    ∑ j : Fin d, lowerTransitionMatrix ε β j j' = 1 := by
  simp_rw [lowerTransitionMatrix_eq_upperTransitionMatrix_revVec]
  rw [← sum_col_upperTransitionMatrix (revVec ε) β (Fin.rev j')]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

private lemma mean_energy_mem_Icc {d : ℕ} [NeZero d] {ε q : Fin d → ℝ}
    (hε : StrictMono ε) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    ∑ j, ε j * q j ∈ Set.Icc (ε 0) (ε (lastIdx d)) := by
  have hle_last : ∀ j : Fin d, j ≤ lastIdx d := fun j ↦
    Fin.le_iff_val_le_val.mpr (by have hj := j.isLt; simp only [val_lastIdx]; omega)
  constructor
  · calc ε 0 = ∑ j, ε 0 * q j := by rw [← Finset.mul_sum, hq1, mul_one]
      _ ≤ ∑ j, ε j * q j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hε.monotone (Fin.zero_le j)) (hq0 j)
  · calc ∑ j, ε j * q j ≤ ∑ j, ε (lastIdx d) * q j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hε.monotone (hle_last j)) (hq0 j)
      _ = ε (lastIdx d) := by rw [← Finset.mul_sum, hq1, mul_one]

private lemma abs_upperHeatFlow_le_of_nonneg {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {β : ℝ} (hβ : 0 ≤ β) :
    |upperHeatFlow ε p β| ≤ ε (lastIdx d) - ε 0 := by
  have hp_mem := mean_energy_mem_Icc hε hp0 hp1
  rw [← sum_upperTransitionMatrix_eq_upperHeatFlow]
  let q : Fin d → ℝ := fun j ↦ ∑ j', upperTransitionMatrix ε β j j' * p j'
  have hq_eq : (∑ j, ∑ j', ε j * upperTransitionMatrix ε β j j' * p j') = ∑ j, ε j * q j :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [q, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_nonneg : ∀ j j', 0 ≤ upperTransitionMatrix ε β j j' := fun j j' ↦ by
    rw [upperTransitionMatrix_apply]
    refine mul_nonneg (Real.exp_pos _).le (add_nonneg (Finset.sum_nonneg fun s _ ↦ ?_)
      (mul_nonneg (by positivity) (Real.exp_pos _).le))
    by_cases hs : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left hs]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
      nlinarith [hε (show s < ⟨s.1 + 1, hs.2⟩ from Fin.lt_def.mpr (Nat.lt_succ_self s.1))]
    · rw [dite_eq_right hs]
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦
    Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hG_nonneg j j') (hp0 j')
  have hq1 : ∑ j, q j = 1 := by
    simp only [q]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_col_upperTransitionMatrix, one_mul, hp1]
  have hq_mem := mean_energy_mem_Icc hε hq0 hq1
  rw [hq_eq, abs_le]
  exact ⟨by linarith [hq_mem.1, hp_mem.2], by linarith [hq_mem.2, hp_mem.1]⟩

/-- Uniform bound on the extended heat flow: $|\bar Q_{\mathrm{A}}(\beta)| \le \varepsilon_{d-1} -
\varepsilon_0$ for every probability vector $p$ and every $\beta \in \mathbb{R}$. -/
theorem abs_extendedHeatFlow_le {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (β : ℝ) :
    |extendedHeatFlow ε p β| ≤ ε (lastIdx d) - ε 0 := by
  by_cases hβ : 0 < β
  · rw [extendedHeatFlow_of_pos _ _ hβ]
    exact abs_upperHeatFlow_le_of_nonneg hε hp0 hp1 hβ.le
  · rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ), lowerHeatFlow_eq_neg_upperHeatFlow_revNeg,
      abs_neg]
    have hp0_rev : ∀ j, 0 ≤ revVec p j := fun j ↦ by simpa [revVec_apply] using hp0 (Fin.rev j)
    have hsum_rev : ∑ j : Fin d, revVec p j = 1 :=
      (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by simp [revVec_apply]).trans hp1
    have hbd := abs_upperHeatFlow_le_of_nonneg (strictMono_revNeg hε)
      hp0_rev hsum_rev (neg_nonneg.mpr (not_lt.mp hβ))
    have hlast : Fin.rev (lastIdx d) = 0 := by
      ext; simp only [Fin.val_rev, val_lastIdx, Fin.val_zero]; have h := NeZero.pos d; omega
    have h0 : Fin.rev (0 : Fin d) = lastIdx d := by
      ext; simp only [Fin.val_rev, val_lastIdx, Fin.val_zero]
    simpa only [revNeg_apply, hlast, h0, neg_sub_neg] using hbd

/-- Divergence $\lim_{\beta \to -\infty} Q_{\mathrm{A}}^+(\beta) = +\infty$ when $p \ge 0$ has a
strictly positive entry below `lastIdx d`. -/
theorem tendsto_upperHeatFlow_atBot {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hpos : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j) :
    Tendsto (upperHeatFlow ε p) atBot atTop := by
  have hd0 := deriv_upperHeatFlow_neg hε hp0 hpos 0
  have hmono_deriv : Monotone (deriv (upperHeatFlow ε p)) := by
    rw [← monotoneOn_univ]
    exact monotoneOn_of_deriv_nonneg convex_univ
      (differentiable_deriv_upperHeatFlow ε p).continuous.continuousOn
      (differentiable_deriv_upperHeatFlow ε p).differentiableOn fun β _ ↦ by
        have h2 := alternating_iteratedDeriv_upperHeatFlow_pos hε hp0 hpos (by norm_num : 1 ≤ 2) β
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
        linarith [show (-1 : ℝ) ^ 2 = 1 by norm_num]
  have hlin : Tendsto (fun β : ℝ ↦ upperHeatFlow ε p 0 + deriv (upperHeatFlow ε p) 0 * β)
      atBot atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.const_mul_atBot_of_neg hd0 tendsto_id)
  refine tendsto_atTop_mono' atBot ?_ hlin
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ
  have hdiff : Differentiable ℝ (upperHeatFlow ε p) := fun x ↦
    (analyticOnNhd_upperHeatFlow ε p x (Set.mem_univ x)).differentiableAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (upperHeatFlow ε p) hβ
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hle := (div_le_iff₀ (sub_pos.mpr hβ)).mp (hslope.symm.trans_le (hmono_deriv hc.2.le))
  linarith

/-- Positive-infinity limit:
$\lim_{\beta \to +\infty} \bar Q_{\mathrm{A}}(\beta) = -\sum_{1 \le j < k \le d}
\frac{p_k}{k(k-1)} \sum_{l < k} (\varepsilon_k - \varepsilon_l)$. -/
theorem tendsto_extendedHeatFlow_atTop {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε)
    (p : Fin d → ℝ) :
    Tendsto (extendedHeatFlow ε p) atTop
      (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if j < k then
        (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
      else 0))) := by
  have hev : ∀ᶠ β : ℝ in atTop, extendedHeatFlow ε p β = upperHeatFlow ε p β :=
    (eventually_gt_atTop 0).mono fun β hβ ↦ extendedHeatFlow_of_pos ε p hβ
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [funext (upperHeatFlow_def ε p), ← Finset.sum_neg_distrib]
  refine tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε k - ε j))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr (hε hjk)))
          tendsto_id).congr fun β ↦ by dsimp; ring)
    simpa [neg_div, neg_mul] using (((hexp.mul_const (p j)).sub tendsto_const_nhds).div_const
      ((k.1 + 1 : ℝ) * (k.1 : ℝ))).mul_const (∑ l : Fin d, if l < k then (ε k - ε l) else 0)
  · simp [hjk]

/-- The $+\infty$ heat-flow limit is strictly negative iff $p$ has a strictly
positive entry above index $0$. -/
theorem asymptotic_atTop_neg_iff {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j) :
    -(∑ k : Fin d, ∑ j : Fin d, if j < k then
        (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
      else 0) < 0 ↔ ∃ k : Fin d, 0 < k.1 ∧ 0 < p k := by
  rw [neg_lt_zero]
  have hnonneg : ∀ k j : Fin d, 0 ≤ (if j < k then
      (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
      else 0) := fun k j ↦ by
    by_cases hjk : j < k
    · rw [ite_eq_left hjk]
      exact mul_nonneg (div_nonneg (hp0 k) (by positivity))
        (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg hε l k)
    · simp [hjk]
  constructor
  · intro hpos
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    by_cases hjk : j < k
    · refine ⟨k, lt_of_le_of_lt (Nat.zero_le j.1) (Fin.lt_def.mp hjk), ?_⟩
      by_contra hpk
      simp [hjk, le_antisymm (not_lt.mp hpk) (hp0 k)] at hj
    · simp [hjk] at hj
  · rintro ⟨k₀, hk₀_pos, hpk₀⟩
    have : NeZero d := ⟨by have hk := k₀.isLt; omega⟩
    have h0k₀ : (0 : Fin d) < k₀ := Fin.lt_def.mpr hk₀_pos
    refine Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg k j)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos' (fun j _ ↦ hnonneg k₀ j)
        ⟨0, Finset.mem_univ 0, ?_⟩⟩
    rw [ite_eq_left h0k₀]
    have hk_cast : 0 < (k₀.1 : ℝ) := Nat.cast_pos.mpr hk₀_pos
    exact mul_pos (div_pos hpk₀ (by positivity))
      (Finset.sum_pos' (fun l _ ↦ gap_ite_nonneg hε l k₀)
        ⟨0, Finset.mem_univ 0, by rw [ite_eq_left h0k₀]; exact sub_pos.mpr (hε h0k₀)⟩)

private lemma limit_atBot_eq_revNeg {d : ℕ} (ε p : Fin d → ℝ) :
    -(∑ k : Fin d, ∑ j : Fin d, if k < j then
      (p k / (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
        ∑ l : Fin d, if k < l then (ε k - ε l) else 0 else 0) =
    ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (revVec p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (revNeg ε k - revNeg ε l) else 0 else 0 := by
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, revVec_apply, Fin.rev_rev]
  by_cases hkj : k < j
  · have hrev : Fin.rev j < Fin.rev k := Fin.rev_lt_rev.mpr hkj
    rw [ite_eq_left hkj, ite_eq_left hrev, ← mul_neg]
    have hden : ((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ) =
        (((Fin.rev k).1 + 1 : ℝ) * ((Fin.rev k).1 : ℝ)) := by
      have hk := k.isLt; simp only [Fin.val_rev]
      rw [show d - k.1 = d - (k.1 + 1) + 1 by omega, show d - 1 - k.1 = d - (k.1 + 1) by omega]
      push_cast; rfl
    have hsum : -(∑ l : Fin d, if k < l then (ε k - ε l) else 0) =
        ∑ l : Fin d, if l < Fin.rev k then (revNeg ε (Fin.rev k) - revNeg ε l) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
      simp only [Fin.revPerm_apply, revNeg_apply, Fin.rev_rev]
      by_cases hkl : k < l
      · rw [ite_eq_left hkl, ite_eq_left (Fin.rev_lt_rev.mpr hkl)]; ring
      · rw [ite_eq_right hkl, ite_eq_right (fun h ↦ hkl (Fin.rev_lt_rev.mp h)), neg_zero]
    rw [hden, hsum]
  · rw [ite_eq_right hkj, ite_eq_right (fun h ↦ hkj (Fin.rev_lt_rev.mp h)), neg_zero]

/-- Negative-infinity limit:
$\lim_{\beta \to -\infty} \bar Q_{\mathrm{A}}(\beta) = -\sum_{1 \le k < j \le d}
\frac{p_k}{(d - k)(d - 1 - k)} \sum_{l > k} (\varepsilon_k - \varepsilon_l)$. -/
theorem tendsto_extendedHeatFlow_atBot {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε)
    (p : Fin d → ℝ) :
    Tendsto (extendedHeatFlow ε p) atBot
      (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if k < j then
        (p k / (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
          ∑ l : Fin d, if k < l then (ε k - ε l) else 0
      else 0))) := by
  have hev : ∀ᶠ β : ℝ in atBot,
      extendedHeatFlow ε p β = -extendedHeatFlow (revNeg ε) (revVec p) (-β) := by
    refine (eventually_lt_atBot 0).mono fun β hβ ↦ ?_
    rw [extendedHeatFlow_of_nonpos _ _ hβ.le, lowerHeatFlow_eq_neg_upperHeatFlow_revNeg,
      extendedHeatFlow_of_pos _ _ (neg_pos.mpr hβ)]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have htop := ((tendsto_extendedHeatFlow_atTop (strictMono_revNeg hε) (revVec p)).comp
    tendsto_neg_atBot_atTop).neg
  rw [neg_neg] at htop
  rw [limit_atBot_eq_revNeg]
  exact htop.congr fun _ ↦ rfl

/-- The $-\infty$ heat-flow limit is strictly positive iff $p$ has a strictly
positive entry below `lastIdx d`. -/
theorem asymptotic_atBot_pos_iff {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j) :
    0 < -(∑ k : Fin d, ∑ j : Fin d, if k < j then
        (p k / (((d - k.1 : ℕ) : ℝ) * ((d - 1 - k.1 : ℕ) : ℝ))) *
          ∑ l : Fin d, if k < l then (ε k - ε l) else 0
      else 0) ↔ ∃ k : Fin d, k.1 + 1 < d ∧ 0 < p k := by
  have hp0_rev : ∀ j, 0 ≤ revVec p j := fun j ↦ by simpa [revVec_apply] using hp0 (Fin.rev j)
  rw [limit_atBot_eq_revNeg, ← neg_lt_zero,
    asymptotic_atTop_neg_iff (strictMono_revNeg hε) hp0_rev]
  exact ⟨fun ⟨k, hk, hpk⟩ ↦ ⟨Fin.rev k, by simp only [Fin.val_rev]; have h := k.isLt; omega,
      by simpa [revVec_apply] using hpk⟩,
    fun ⟨k, hk, hpk⟩ ↦ ⟨Fin.rev k, by simp only [Fin.val_rev]; omega,
      by simpa [revVec_apply] using hpk⟩⟩

end MonotonicityAndBounds

end Papers.arxiv_2606_31969

end
