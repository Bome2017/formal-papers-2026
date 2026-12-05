module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Normalized Orbits, Monotone Reindexing, and Divergence Necessity (`arXiv:2610.19545v1`)

Formalization of the normalized orbit construction, diagonal normal operator characterization on
`ℓ²(ℕ, ℂ)`, monotone reindexing of prescribed radii `r_j → 1` with its unitary coordinate
permutation on `ℓ²(ℕ, ℂ)`, non-vanishing iterates for normalized orbit frames, the trace-class
necessity direction `(1) → (2)` of Theorem 4.3, and an explicit geometric-radius sharpness witness
from James Tian, *Normalized Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`,
`orbit2.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_19545.normalizedOrbit` (`normalizedOrbit_def`, `normalizedOrbit_apply`),
  `Papers.arxiv_2610_19545.norm_normalizedOrbit_eq_one`,
  `Papers.arxiv_2610_19545.normalizedOrbit_map_linearIsometryEquiv`.
* `Papers.arxiv_2610_19545.isStarNormal_diagonalCLM`,
  `Papers.arxiv_2610_19545.eq_diagonalCLM_of_apply_single`,
  `Papers.arxiv_2610_19545.diagonalCLM_pow_apply`.
* `Papers.arxiv_2610_19545.monotone_reindex_equiv`,
  `Papers.arxiv_2610_19545.lpPermLinearIsometryEquiv` (`lpPermLinearIsometryEquiv_def`,
  `lpPermLinearIsometryEquiv_apply`, `lpPermLinearIsometryEquiv_symm_apply`,
  `lpPermLinearIsometryEquiv_symm`, `lpPermLinearIsometryEquiv_single`).
* `Papers.arxiv_2610_19545.iterate_ne_zero_of_isHilbertFrame_normalizedOrbit`,
  `Papers.arxiv_2610_19545.thm_4_3_diverges_of_isHilbertFrame`,
  `Papers.arxiv_2610_19545.not_isHilbertFrame_normalizedOrbit_geometric`.

## Source correspondence

* `orbit2.tex`, Section 1 and Section 4 (lines 51–58, 815–821,
  949–952): normalized orbit `{T^n g / ‖T^n g‖}_{n ≥ 0}`, diagonal normal operators
  `T e_j = λ_j e_j` on `ℓ²(ℕ, ℂ)`, and non-vanishing iterates `(T^n) g ≠ 0` (`normalizedOrbit`,
  `isStarNormal_diagonalCLM`, `eq_diagonalCLM_of_apply_single`, `diagonalCLM_pow_apply`,
  `iterate_ne_zero_of_isHilbertFrame_normalizedOrbit`).
* `orbit2.tex`, Section 2 and Section 4 (lines 292–297, 945–946):
  monotone reordering `0 < r_{σ(0)} ≤ r_{σ(1)} ≤ ⋯ < 1` when `r_j → 1` and unitary coordinate
  permutation returning to the original indexing (`monotone_reindex_equiv`,
  `lpPermLinearIsometryEquiv`, `normalizedOrbit_map_linearIsometryEquiv`).
* `orbit2.tex`, Theorem 4.3 (`\label{thm:4-3}`, `(1) → (2)`,
  lines 948–1012): necessity of `∑ (1 - r_j²) = ∞` via the defect identity
  `⟨x_n, D x_n⟩ = 1 - ‖T^{n+1} g‖² / ‖T^n g‖²` and finite-product lower bound
  `‖T^L g‖² / ‖T^N g‖² = ∏_{n=N}^{L-1} (1 - a_n) > 1/2`, formalized in
  `thm_4_3_diverges_of_isHilbertFrame` with geometric-radius sharpness witness
  `not_isHilbertFrame_normalizedOrbit_geometric`.

## Formalization Notes

None.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace ENNReal lp

namespace Papers.arxiv_2610_19545

/-! ### Normalized orbits and diagonal normal operators on `ℓ²(ℕ, ℂ)` -/

section NormalizedOrbitBasics

/-- Normalized orbit `fun n ↦ ‖(T ^ n) g‖⁻¹ • (T ^ n) g` of a bounded linear operator `T` at
`g`. -/
noncomputable def normalizedOrbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (g : H) (n : ℕ) : H :=
  ‖(T ^ n) g‖⁻¹ • (T ^ n) g

/-- Definitional equation for `normalizedOrbit`. -/
theorem normalizedOrbit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (g : H) :
    normalizedOrbit T g = fun n ↦ ‖(T ^ n) g‖⁻¹ • (T ^ n) g := by rfl

/-- Pointwise evaluation formula for `normalizedOrbit`. -/
@[simp, grind =] theorem normalizedOrbit_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (g : H) (n : ℕ) :
    normalizedOrbit T g n = ‖(T ^ n) g‖⁻¹ • (T ^ n) g := by rfl

/-- Every nonzero iterate `(T ^ n) g ≠ 0` gives a unit-norm vector in `normalizedOrbit T g`. -/
theorem norm_normalizedOrbit_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {g : H} {n : ℕ} (hne : (T ^ n) g ≠ 0) :
    ‖normalizedOrbit T g n‖ = 1 := by
  rw [normalizedOrbit_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Intertwining a bounded linear operator `T` with `T'` along a surjective linear isometry `U`
transports `normalizedOrbit T g` to `normalizedOrbit T' (U g)`. -/
theorem normalizedOrbit_map_linearIsometryEquiv {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {U : H ≃ₗᵢ[ℂ] H'} {T : H →L[ℂ] H} {T' : H' →L[ℂ] H'}
    (hconj : ∀ y : H, T' (U y) = U (T y))
    (g : H) (n : ℕ) :
    normalizedOrbit T' (U g) n = U (normalizedOrbit T g n) := by
  have hpow : (T' ^ n) (U g) = U ((T ^ n) g) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hconj]
  rw [normalizedOrbit_apply, hpow, U.norm_map, normalizedOrbit_apply]
  exact (U.map_smul (‖(T ^ n) g‖⁻¹ : ℝ) ((T ^ n) g)).symm

/-- Any bounded diagonal multiplier `lp.diagonalCLM (p := 2) d` on `ℓ²(ℕ, ℂ)` is normal. -/
theorem isStarNormal_diagonalCLM (d : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    IsStarNormal (lp.diagonalCLM (p := 2) d) := by
  let dStar : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨fun i ↦ star (d i), memℓp_infty ⟨‖d‖, by
    rintro y ⟨i, rfl⟩
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero d i⟩⟩
  have hadj :
      star (lp.diagonalCLM (p := 2) d) = lp.diagonalCLM (p := 2) dStar := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff
      (lp.diagonalCLM (p := 2) dStar) (lp.diagonalCLM (p := 2) d)).mpr fun y z ↦ ?_).symm
    simp only [lp.inner_eq_tsum, lp.diagonalCLM_apply, dStar]
    refine tsum_congr fun i ↦ ?_
    simp only [RCLike.inner_apply, map_mul, starRingEnd_apply, star_star]
    ring
  refine ⟨?_⟩
  rw [hadj]
  ext x i
  change ((lp.diagonalCLM (p := 2) dStar) ((lp.diagonalCLM (p := 2) d) x)) i =
    ((lp.diagonalCLM (p := 2) d) ((lp.diagonalCLM (p := 2) dStar) x)) i
  simp only [lp.diagonalCLM_apply, dStar]
  ring

/-- A bounded linear operator `T` on `ℓ²(ℕ, ℂ)` acting by
`T (lp.single 2 j 1) = d j • lp.single 2 j 1` on the standard coordinate vectors coincides with
`lp.diagonalCLM (p := 2) d`. -/
theorem eq_diagonalCLM_of_apply_single {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {d : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hsingle : ∀ j : ℕ, T (lp.single 2 j 1) = d j • lp.single 2 j 1) :
    T = lp.diagonalCLM (p := 2) d := by
  ext x j
  have hhas : HasSum (fun i : ℕ ↦ lp.single 2 i (x i)) x :=
    lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) x
  have hT_has : HasSum (fun i : ℕ ↦ T (lp.single 2 i (x i))) (T x) := T.hasSum hhas
  have hD_has : HasSum (fun i : ℕ ↦ lp.diagonalCLM (p := 2) d (lp.single 2 i (x i)))
      (lp.diagonalCLM (p := 2) d x) := (lp.diagonalCLM (p := 2) d).hasSum hhas
  have hterm : ∀ i : ℕ, T (lp.single 2 i (x i)) =
      lp.diagonalCLM (p := 2) d (lp.single 2 i (x i)) := by
    intro i
    have hsm : ∀ c : ℂ, lp.single (E := fun _ : ℕ ↦ ℂ) 2 i c = c • lp.single 2 i 1 := fun c ↦ by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [hsm (x i), map_smul, hsingle i, map_smul, lp.diagonalCLM_single, mul_one, hsm (d i)]
  have hT_eq : T x = lp.diagonalCLM (p := 2) d x :=
    hT_has.unique (hD_has.congr_fun fun i ↦ hterm i)
  rw [hT_eq]

/-- Coordinatewise action of powers `(lp.diagonalCLM (p := 2) d ^ n) x i = d i ^ n * x i`. -/
theorem diagonalCLM_pow_apply (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    ((lp.diagonalCLM (p := 2) d ^ n) x : ℕ → ℂ) i = d i ^ n * x i := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lp.diagonalCLM_apply, ih, pow_succ', mul_assoc]

end NormalizedOrbitBasics

/-! ### Monotone reindexing of prescribed radii `r_j → 1` and coordinate permutations -/

section MonotoneReindexing

private lemma finite_le_of_tendsto_one {r : ℕ → ℝ}
    (hr_lim : Tendsto r atTop (𝓝 1)) (c : ℝ) (hc : c < 1) :
    {i : ℕ | r i ≤ c}.Finite := by
  have hev : ∀ᶠ i in atTop, c < r i := hr_lim.eventually (lt_mem_nhds hc)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine (Set.finite_lt_nat N).subset fun i hi ↦ ?_
  by_contra hnot
  exact absurd (hN i (Nat.not_lt.mp hnot)) (not_lt.mpr hi)

private noncomputable def predFinset (r : ℕ → ℝ) (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) (k : ℕ) : Finset ℕ :=
  (finite_le_of_tendsto_one hr_lim (r k) (hr_lt k)).toFinset.filter
    fun i ↦ r i < r k ∨ (r i = r k ∧ i < k)

private lemma mem_predFinset_iff {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) (i k : ℕ) :
    i ∈ predFinset r hr_lt hr_lim k ↔ r i < r k ∨ (r i = r k ∧ i < k) := by
  simp only [predFinset, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    and_iff_right_iff_imp]
  rintro (h | ⟨h, _⟩) <;> exact h.le

private lemma predFinset_trans {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) {i j k : ℕ}
    (hij : i ∈ predFinset r hr_lt hr_lim j)
    (hjk : j ∈ predFinset r hr_lt hr_lim k) :
    i ∈ predFinset r hr_lt hr_lim k := by
  rw [mem_predFinset_iff] at hij hjk ⊢
  rcases hij with hi | ⟨hi, hij'⟩ <;> rcases hjk with hj | ⟨hj, hjk'⟩
  · exact Or.inl (hi.trans hj)
  · exact Or.inl (hi.trans_eq hj)
  · exact Or.inl (hi.symm ▸ hj)
  · exact Or.inr ⟨hi.trans hj, hij'.trans hjk'⟩

private lemma predFinset_irrefl {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) (k : ℕ) :
    k ∉ predFinset r hr_lt hr_lim k := by
  rw [mem_predFinset_iff]
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma predFinset_trichotomous {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) (i j : ℕ) :
    i ∈ predFinset r hr_lt hr_lim j ∨ i = j ∨ j ∈ predFinset r hr_lt hr_lim i := by
  simp only [mem_predFinset_iff]
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hij⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every sequence `r : ℕ → ℝ` with `r j < 1` and `Tendsto r atTop (𝓝 1)` admits a permutation
`σ : ℕ ≃ ℕ` such that `Monotone (r ∘ σ)`. -/
theorem monotone_reindex_equiv {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    (hr_lim : Tendsto r atTop (𝓝 1)) :
    ∃ σ : ℕ ≃ ℕ, Monotone (r ∘ σ) := by
  let rank : ℕ → ℕ := fun k ↦ (predFinset r hr_lt hr_lim k).card
  have hrank_lt : ∀ {i k : ℕ}, i ∈ predFinset r hr_lt hr_lim k → rank i < rank k := by
    intro i k hik
    refine Finset.card_lt_card ⟨fun x hx ↦ predFinset_trans hr_lt hr_lim hx hik, ?_⟩
    intro hsub
    exact predFinset_irrefl hr_lt hr_lim i (hsub hik)
  have hrank_inj : Function.Injective rank := by
    intro i j hij
    rcases predFinset_trichotomous hr_lt hr_lim i j with h | rfl | h
    · exact absurd hij (hrank_lt h).ne
    · rfl
    · exact absurd hij.symm (hrank_lt h).ne
  have hrank_surj : Function.Surjective rank := by
    intro m
    have hinf : (Set.range rank).Infinite := Set.infinite_range_of_injective hrank_inj
    obtain ⟨y, ⟨k₁, rfl⟩, hk₁⟩ := (hinf.sdiff (Set.finite_le_nat m)).nonempty
    have hm_lt : m < rank k₁ := by simpa using hk₁
    let T₀ : Finset ℕ := insert k₁ (predFinset r hr_lt hr_lim k₁)
    have hT₀_down : ∀ {a b : ℕ}, b ∈ T₀ → a ∈ predFinset r hr_lt hr_lim b → a ∈ T₀ := by
      intro a b hb hab
      rw [Finset.mem_insert] at hb ⊢
      rcases hb with rfl | hb
      · exact Or.inr hab
      · exact Or.inr (predFinset_trans hr_lt hr_lim hab hb)
    have hrank_mem : ∀ k ∈ T₀, rank k < T₀.card := by
      intro k hk
      refine Finset.card_lt_card ⟨fun x hx ↦ hT₀_down hk hx, ?_⟩
      intro hsub
      exact predFinset_irrefl hr_lt hr_lim k (hsub hk)
    let img : Finset ℕ := T₀.image rank
    have himg_card : img.card = T₀.card := Finset.card_image_of_injective T₀ hrank_inj
    have himg_sub : img ⊆ Finset.range T₀.card := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (hrank_mem k hk)
    have himg_eq : img = Finset.range T₀.card :=
      Finset.eq_of_subset_of_card_le himg_sub (by simp [himg_card])
    have hm_in_range : m ∈ Finset.range T₀.card := by
      rw [Finset.mem_range]
      exact lt_trans hm_lt (hrank_mem k₁ (Finset.mem_insert_self _ _))
    rw [← himg_eq, Finset.mem_image] at hm_in_range
    obtain ⟨k, hk_mem, hk_eq⟩ := hm_in_range
    exact ⟨k, hk_eq⟩
  let e : ℕ ≃ ℕ := Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩
  refine ⟨e.symm, fun a b hab ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hrank_ab : rank (e.symm a) < rank (e.symm b) := by
      change e (e.symm a) < e (e.symm b)
      simpa using hlt
    rcases predFinset_trichotomous hr_lt hr_lim (e.symm a) (e.symm b) with h | heq | h
    · rw [mem_predFinset_iff] at h
      rcases h with hlt' | ⟨heq', _⟩
      · exact hlt'.le
      · exact heq'.le
    · rw [heq] at hrank_ab
      exact absurd hrank_ab (lt_irrefl _)
    · exact absurd (hrank_lt h) (not_lt.mpr hrank_ab.le)

private lemma memℓp_two_comp_equiv (τ : ℕ ≃ ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun j : ℕ ↦ x (τ j)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]; positivity
  exact memℓp_gen (((lp.memℓp x).summable hp).comp_injective τ.injective)

/-- Unitary coordinate-permutation equivalence on `ℓ²(ℕ, ℂ)` induced by `σ : ℕ ≃ ℕ`, mapping
`x` to `fun j ↦ x (σ.symm j)` with inverse `y ↦ fun j ↦ y (σ j)`. -/
noncomputable def lpPermLinearIsometryEquiv (σ : ℕ ≃ ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun j ↦ x (σ.symm j), memℓp_two_comp_equiv σ.symm x⟩
  invFun y := ⟨fun j ↦ y (σ j), memℓp_two_comp_equiv σ y⟩
  left_inv x := by ext j; simp
  right_inv y := by ext j; simp
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]; positivity
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact σ.symm.tsum_eq fun i ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal

/-- Coordinatewise function equation for `lpPermLinearIsometryEquiv σ`. -/
theorem lpPermLinearIsometryEquiv_def (σ : ℕ ≃ ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (lpPermLinearIsometryEquiv σ x : ℕ → ℂ) = fun j ↦ x (σ.symm j) := by rfl

/-- Coordinate evaluation of `lpPermLinearIsometryEquiv σ`. -/
@[simp, grind =] theorem lpPermLinearIsometryEquiv_apply (σ : ℕ ≃ ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    lpPermLinearIsometryEquiv σ x j = x (σ.symm j) := by rfl

/-- Coordinate evaluation of `(lpPermLinearIsometryEquiv σ).symm`. -/
@[simp, grind =] theorem lpPermLinearIsometryEquiv_symm_apply (σ : ℕ ≃ ℕ)
    (y : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (lpPermLinearIsometryEquiv σ).symm y j = y (σ j) := by rfl

/-- Inverting `lpPermLinearIsometryEquiv σ` coincides with `lpPermLinearIsometryEquiv σ.symm`. -/
theorem lpPermLinearIsometryEquiv_symm (σ : ℕ ≃ ℕ) :
    (lpPermLinearIsometryEquiv σ).symm = lpPermLinearIsometryEquiv σ.symm := by
  ext y j
  simp

/-- `lpPermLinearIsometryEquiv σ` maps each coordinate vector `lp.single 2 j c` to
`lp.single 2 (σ j) c`. -/
@[simp, grind =] theorem lpPermLinearIsometryEquiv_single (σ : ℕ ≃ ℕ) (j : ℕ) (c : ℂ) :
    lpPermLinearIsometryEquiv σ (lp.single 2 j c) = lp.single 2 (σ j) c := by
  ext k
  rw [lpPermLinearIsometryEquiv_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = σ j
  · subst hk; simp
  · have hk' : σ.symm k ≠ j := fun h ↦ hk (by rw [← h, σ.apply_symm_apply])
    simp [hk, hk']

end MonotoneReindexing

/-! ### Necessity of `∑ (1 - r_j²) = ∞` for normalized orbit frames -/

section Necessity

private lemma lp_two_summable_norm_sq_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)

private lemma lp_two_tsum_norm_sq_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hn
  simpa [Real.rpow_two] using hn.symm

private lemma prod_one_sub_ge_one_sub_sum {s : Finset ℕ} {a : ℕ → ℝ}
    (ha_nn : ∀ i ∈ s, 0 ≤ a i) (ha_le : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have ha_s_nn : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha_nn j (Finset.mem_insert_of_mem hj)
    have ha_s_le : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha_le j (Finset.mem_insert_of_mem hj)
    have h1 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha_le i (Finset.mem_insert_self i s))
    have hprod_ge := mul_le_mul_of_nonneg_left (ih ha_s_nn ha_s_le) h1
    have hmul_nn : 0 ≤ a i * ∑ j ∈ s, a j :=
      mul_nonneg (ha_nn i (Finset.mem_insert_self i s)) (Finset.sum_nonneg ha_s_nn)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    linarith

private lemma tendsto_sum_tail_lt_half {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : Summable a) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∑ n ∈ Finset.Ico N L, a n < 1 / 2 := by
  have htail := (hasSum_iff_tendsto_nat_of_nonneg ha_nn (∑' n, a n)).mp ha_sum.hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (1 / 4) (by norm_num)
  refine ⟨N, fun L hNL ↦ ?_⟩
  have h1 := hN N le_rfl
  have h2 := hN L hNL
  rw [Real.dist_eq] at h1 h2
  have hsplit : ∑ n ∈ Finset.range L, a n =
      (∑ n ∈ Finset.range N, a n) + ∑ n ∈ Finset.Ico N L, a n :=
    (Finset.sum_range_add_sum_Ico a hNL).symm
  linarith [abs_lt.mp h1, abs_lt.mp h2]

private noncomputable def boundedSeqOfRadii {r : ℕ → ℝ} (hr_lt : ∀ j, r j < 1)
    {lam : ℕ → ℂ} (hlam_norm : ∀ j, ‖lam j‖ = r j) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨lam, memℓp_infty ⟨1, by
    rintro y ⟨j, rfl⟩
    change ‖lam j‖ ≤ 1
    rw [hlam_norm j]
    exact (hr_lt j).le⟩⟩

/-- If `0 < r j < 1` for all `j : ℕ` and a bounded linear operator `T` on `ℓ²(ℕ, ℂ)` acting by
`T (lp.single 2 j 1) = lam j • lp.single 2 j 1` with `‖lam j‖ = r j` generates a Hilbert frame
`normalizedOrbit T g`, then `g ≠ 0`, every iterate `(T ^ n) g` is nonzero, and every vector
`normalizedOrbit T g n` has unit norm. -/
theorem iterate_ne_zero_of_isHilbertFrame_normalizedOrbit {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {lam : ℕ → ℂ} (hlam_norm : ∀ j, ‖lam j‖ = r j)
    (hT_single : ∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1)
    {g : lp (fun _ : ℕ ↦ ℂ) 2} {A B : ℝ}
    (hframe : IsHilbertFrame ℂ (normalizedOrbit T g) A B) :
    g ≠ 0 ∧ (∀ n : ℕ, (T ^ n) g ≠ 0) ∧ (∀ n : ℕ, ‖normalizedOrbit T g n‖ = 1) := by
  let d := boundedSeqOfRadii hr_lt hlam_norm
  have hT_eq : T = lp.diagonalCLM (p := 2) d :=
    eq_diagonalCLM_of_apply_single (d := d) hT_single
  have hg_ne : g ≠ 0 := by
    intro hg0
    subst hg0
    have hx0 : ∀ n : ℕ, normalizedOrbit T 0 n = 0 := fun n ↦ by
      rw [normalizedOrbit_apply, map_zero]
      exact smul_zero (‖(0 : lp (fun _ : ℕ ↦ ℂ) 2)‖⁻¹)
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he0_zero : e0 = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun n ↦ by
      rw [hx0 n, inner_zero_left]
    have hnorm := congrArg norm he0_zero
    simp [e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] at hnorm
  have hiter_ne : ∀ n : ℕ, (T ^ n) g ≠ 0 := by
    intro n hzero
    apply hg_ne
    ext j
    have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z j) hzero
    rw [hT_eq, diagonalCLM_pow_apply, lp.coeFn_zero, Pi.zero_apply] at hcoord
    have hd_ne : d j ≠ 0 := by
      rw [← norm_ne_zero_iff]
      change ‖lam j‖ ≠ 0
      rw [hlam_norm j]
      exact (hr_pos j).ne'
    exact (mul_eq_zero.mp hcoord).resolve_left (pow_ne_zero n hd_ne)
  exact ⟨hg_ne, hiter_ne, fun n ↦ norm_normalizedOrbit_eq_one (hiter_ne n)⟩

/-- If `0 < r j < 1` for all `j : ℕ` and a bounded linear operator `T` on `ℓ²(ℕ, ℂ)` satisfying
`T (lp.single 2 j 1) = lam j • lp.single 2 j 1` with `‖lam j‖ = r j` generates a Hilbert frame
`normalizedOrbit T g`, then the defect series `∑ (1 - r j ^ 2)` diverges
(`¬ Summable (fun j ↦ 1 - r j ^ 2)`). -/
theorem thm_4_3_diverges_of_isHilbertFrame {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {lam : ℕ → ℂ} (hlam_norm : ∀ j, ‖lam j‖ = r j)
    (hT_single : ∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1)
    {g : lp (fun _ : ℕ ↦ ℂ) 2} {A B : ℝ}
    (hframe : IsHilbertFrame ℂ (normalizedOrbit T g) A B) :
    ¬ Summable (fun j ↦ 1 - r j ^ 2) := by
  intro hr_sum
  let d := boundedSeqOfRadii hr_lt hlam_norm
  have hT_eq : T = lp.diagonalCLM (p := 2) d :=
    eq_diagonalCLM_of_apply_single (d := d) hT_single
  have hiter_ne : ∀ n : ℕ, (T ^ n) g ≠ 0 :=
    (iterate_ne_zero_of_isHilbertFrame_normalizedOrbit hr_pos hr_lt hlam_norm hT_single
      hframe).2.1
  let x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := normalizedOrbit T g
  have hcoord_sq : ∀ k j : ℕ, ‖((T ^ k) g : ℕ → ℂ) j‖ ^ 2 = r j ^ (2 * k) * ‖g j‖ ^ 2 := by
    intro k j
    rw [hT_eq, diagonalCLM_pow_apply, norm_mul, norm_pow]
    change (‖lam j‖ ^ k * ‖g j‖) ^ 2 = _
    rw [hlam_norm j, mul_pow, ← pow_mul, mul_comm k 2]
  have hiter_norm_sq : ∀ n : ℕ,
      ‖(T ^ n) g‖ ^ 2 = ∑' j : ℕ, r j ^ (2 * n) * ‖g j‖ ^ 2 := fun n ↦ by
    rw [← lp_two_tsum_norm_sq_nat ((T ^ n) g)]
    exact tsum_congr (hcoord_sq n)
  have hiter_norm_sq_pos : ∀ n : ℕ, 0 < ‖(T ^ n) g‖ ^ 2 :=
    fun n ↦ sq_pos_of_pos (norm_pos_iff.mpr (hiter_ne n))
  let a : ℕ → ℝ := fun n ↦ 1 - ‖(T ^ (n + 1)) g‖ ^ 2 / ‖(T ^ n) g‖ ^ 2
  have ha_lt_one : ∀ n : ℕ, a n < 1 := fun n ↦ by
    dsimp [a]
    linarith [div_pos (hiter_norm_sq_pos (n + 1)) (hiter_norm_sq_pos n)]
  have ha_eq_tsum : ∀ n : ℕ,
      a n = ∑' j : ℕ, (1 - r j ^ 2) * ‖x n j‖ ^ 2 := by
    intro n
    have hxn_coord : ∀ j : ℕ, ‖x n j‖ ^ 2 = r j ^ (2 * n) * ‖g j‖ ^ 2 / ‖(T ^ n) g‖ ^ 2 := by
      intro j
      change ‖‖(T ^ n) g‖⁻¹ • ((T ^ n) g j)‖ ^ 2 = _
      rw [hT_eq, diagonalCLM_pow_apply, norm_smul, norm_inv, norm_norm, norm_mul, norm_pow]
      change (‖(lp.diagonalCLM (p := 2) d ^ n) g‖⁻¹ * (‖lam j‖ ^ n * ‖g j‖)) ^ 2 = _
      rw [hlam_norm j, ← hT_eq, mul_pow, inv_pow, mul_pow, ← pow_mul, mul_comm n 2,
        inv_mul_eq_div]
    have hs_n : Summable (fun j ↦ r j ^ (2 * n) * ‖g j‖ ^ 2) :=
      (lp_two_summable_norm_sq_nat ((T ^ n) g)).congr (hcoord_sq n)
    have hs_n1 : Summable (fun j ↦ r j ^ (2 * (n + 1)) * ‖g j‖ ^ 2) :=
      (lp_two_summable_norm_sq_nat ((T ^ (n + 1)) g)).congr (hcoord_sq (n + 1))
    have hdiff : ‖(T ^ n) g‖ ^ 2 - ‖(T ^ (n + 1)) g‖ ^ 2 =
        ∑' j : ℕ, (1 - r j ^ 2) * (r j ^ (2 * n) * ‖g j‖ ^ 2) := by
      rw [hiter_norm_sq n, hiter_norm_sq (n + 1), ← hs_n.tsum_sub hs_n1]
      refine tsum_congr fun j ↦ ?_
      have hrpow : r j ^ (2 * (n + 1)) = r j ^ 2 * r j ^ (2 * n) := by
        rw [mul_add, mul_one, pow_add, mul_comm (r j ^ (2 * n))]
      rw [hrpow]
      ring
    have hdiv_eq : (‖(T ^ n) g‖ ^ 2 - ‖(T ^ (n + 1)) g‖ ^ 2) / ‖(T ^ n) g‖ ^ 2 = a n := by
      dsimp [a]
      rw [sub_div, div_self (hiter_norm_sq_pos n).ne']
    rw [← hdiv_eq, hdiff, ← tsum_div_const]
    refine tsum_congr fun j ↦ ?_
    rw [hxn_coord j, mul_div_assoc]
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    rw [ha_eq_tsum n]
    exact tsum_nonneg fun j ↦
      mul_nonneg (sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j])) (sq_nonneg _)
  have hcol_bound : ∀ j : ℕ, Summable (fun n ↦ ‖x n j‖ ^ 2) ∧ ∑' n : ℕ, ‖x n j‖ ^ 2 ≤ B := by
    intro j
    let ej : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 j (1 : ℂ)
    have hej_norm : ‖ej‖ = 1 := by simp [ej, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have hinner_sq : ∀ n : ℕ, ‖⟪x n, ej⟫_ℂ‖ ^ 2 = ‖x n j‖ ^ 2 := fun n ↦ by
      have h' : ⟪ej, x n⟫_ℂ = x n j := by
        dsimp [ej]; rw [lp.inner_single_left]; simp
      have h : ⟪x n, ej⟫_ℂ = star (x n j) := by
        rw [← h']; exact (inner_conj_symm (𝕜 := ℂ) (x n) ej).symm
      rw [h, norm_star]
    have hB_ej := hframe.isBesselFamily.tsum_le ej
    have hS_ej := hframe.isBesselFamily.summable ej
    rw [hej_norm, one_pow, mul_one] at hB_ej
    exact ⟨hS_ej.congr hinner_sq, by
      rwa [show (fun n ↦ ‖x n j‖ ^ 2) = (fun n ↦ ‖⟪x n, ej⟫_ℂ‖ ^ 2) from
        funext fun n ↦ (hinner_sq n).symm]⟩
  have ha_sum_range_le : ∀ L : ℕ, ∑ n ∈ Finset.range L, a n ≤ B * ∑' j : ℕ, (1 - r j ^ 2) := by
    intro L
    have hs_j : ∀ n ∈ Finset.range L, Summable (fun j ↦ (1 - r j ^ 2) * ‖x n j‖ ^ 2) :=
      fun n _ ↦ (lp_two_summable_norm_sq_nat (x n)).of_nonneg_of_le
        (fun j ↦ mul_nonneg (sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j])) (sq_nonneg _))
        fun j ↦ mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hr_pos j, hr_lt j])
    have hswap : ∑ n ∈ Finset.range L, a n =
        ∑' j : ℕ, ∑ n ∈ Finset.range L, (1 - r j ^ 2) * ‖x n j‖ ^ 2 := by
      simp_rw [ha_eq_tsum]
      exact (Summable.tsum_finsetSum hs_j).symm
    rw [hswap]
    have hterm_le : ∀ j : ℕ,
        (∑ n ∈ Finset.range L, (1 - r j ^ 2) * ‖x n j‖ ^ 2) ≤ B * (1 - r j ^ 2) := by
      intro j
      rw [← Finset.mul_sum]
      have hpart : ∑ n ∈ Finset.range L, ‖x n j‖ ^ 2 ≤ B :=
        ((hcol_bound j).1.sum_le_tsum (Finset.range L) fun _ _ ↦ sq_nonneg _).trans
          (hcol_bound j).2
      calc (1 - r j ^ 2) * ∑ n ∈ Finset.range L, ‖x n j‖ ^ 2
          ≤ (1 - r j ^ 2) * B :=
            mul_le_mul_of_nonneg_left hpart (sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j]))
        _ = B * (1 - r j ^ 2) := mul_comm _ _
    have hs_lhs : Summable (fun j : ℕ ↦ ∑ n ∈ Finset.range L, (1 - r j ^ 2) * ‖x n j‖ ^ 2) :=
      summable_sum hs_j
    have hle := hs_lhs.tsum_le_tsum hterm_le (hr_sum.mul_left B)
    rwa [tsum_mul_left] at hle
  have ha_summable : Summable a := summable_of_sum_range_le ha_nn ha_sum_range_le
  obtain ⟨N, hN⟩ := tendsto_sum_tail_lt_half ha_nn ha_summable
  have hprod_eq : ∀ L : ℕ, N ≤ L →
      ‖(T ^ L) g‖ ^ 2 / ‖(T ^ N) g‖ ^ 2 = ∏ n ∈ Finset.Ico N L, (1 - a n) := by
    intro L hNL
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNL
    induction k with
    | zero => simp [Finset.prod_empty, div_self (hiter_norm_sq_pos N).ne']
    | succ k ih =>
      rw [← add_assoc, Finset.prod_Ico_succ_top (by omega)]
      have hstep : 1 - a (N + k) = ‖(T ^ (N + k + 1)) g‖ ^ 2 / ‖(T ^ (N + k)) g‖ ^ 2 := by
        dsimp [a]; ring
      rw [← ih (by omega), hstep]
      have h1 : ‖(T ^ (N + k)) g‖ ^ 2 ≠ 0 := (hiter_norm_sq_pos (N + k)).ne'
      rw [mul_comm, div_mul_div_cancel₀ h1]
  have hlower : ∀ L : ℕ, N ≤ L → (1 / 2 : ℝ) < ‖(T ^ L) g‖ ^ 2 / ‖(T ^ N) g‖ ^ 2 := by
    intro L hNL
    rw [hprod_eq L hNL]
    have hber := prod_one_sub_ge_one_sub_sum (s := Finset.Ico N L) (a := a)
      (fun n _ ↦ ha_nn n) (fun n _ ↦ (ha_lt_one n).le)
    linarith [hN L hNL]
  have htend_zero : Tendsto (fun L : ℕ ↦ ‖(T ^ L) g‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun L : ℕ ↦ ‖(T ^ L) g‖ ^ 2) = fun L ↦ ∑' j : ℕ, r j ^ (2 * L) * ‖g j‖ ^ 2 :=
      funext hiter_norm_sq
    rw [heq]
    have hpt : ∀ j : ℕ, Tendsto (fun L : ℕ ↦ r j ^ (2 * L) * ‖g j‖ ^ 2) atTop (𝓝 0) := by
      intro j
      have hpow : Tendsto (fun L : ℕ ↦ (r j ^ 2) ^ L) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [hr_pos j, hr_lt j])
      have hpow' : Tendsto (fun L : ℕ ↦ r j ^ (2 * L)) atTop (𝓝 0) := by
        simpa [pow_mul] using hpow
      simpa using hpow'.mul_const (‖g j‖ ^ 2)
    have hdom : ∀ L j : ℕ, ‖r j ^ (2 * L) * ‖g j‖ ^ 2‖ ≤ ‖g j‖ ^ 2 := by
      intro L j
      have hnn : 0 ≤ r j ^ (2 * L) * ‖g j‖ ^ 2 :=
        mul_nonneg (pow_nonneg (hr_pos j).le _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hr_pos j).le (hr_lt j).le)
    simpa using tendsto_tsum_of_dominated_convergence (lp_two_summable_norm_sq_nat g) hpt
      (Filter.Eventually.of_forall hdom)
  have hdiv_tend : Tendsto (fun L : ℕ ↦ ‖(T ^ L) g‖ ^ 2 / ‖(T ^ N) g‖ ^ 2) atTop (𝓝 0) := by
    simpa using htend_zero.div_const (‖(T ^ N) g‖ ^ 2)
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hdiv_tend (1 / 4) (by norm_num)
  have hdist := hL (max N L) (le_max_right _ _)
  have hgt := hlower (max N L) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (hiter_norm_sq_pos _) (hiter_norm_sq_pos N))]
    at hdist
  linarith

/-- Sharpness witness on `ℓ²(ℕ, ℂ)`: for `r j = 1 - 2⁻¹ ^ (j + 2)`, one has `0 < r j < 1`,
`Tendsto r atTop (𝓝 1)`, and `Summable (fun j ↦ 1 - r j ^ 2)`, so no bounded linear operator `T`
acting diagonally on standard coordinate vectors with `‖lam j‖ = r j` and no `g ∈ ℓ²(ℕ, ℂ)` can
generate a Hilbert frame `normalizedOrbit T g`. -/
theorem not_isHilbertFrame_normalizedOrbit_geometric :
    let r : ℕ → ℝ := fun j ↦ 1 - (2⁻¹ : ℝ) ^ (j + 2)
    (∀ j, 0 < r j) ∧ (∀ j, r j < 1) ∧ Tendsto r atTop (𝓝 1) ∧
      Summable (fun j ↦ 1 - r j ^ 2) ∧
      ∀ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ j, ‖lam j‖ = r j) →
        (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) →
        ∀ A B : ℝ, ¬ IsHilbertFrame ℂ (normalizedOrbit T g) A B := by
  let r : ℕ → ℝ := fun j ↦ 1 - (2⁻¹ : ℝ) ^ (j + 2)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by
    have hlt : (2⁻¹ : ℝ) ^ (j + 2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    dsimp [r]
    linarith
  have hr_lt : ∀ j, r j < 1 := fun j ↦ by
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (j + 2) := by positivity
    dsimp [r]
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hpow : Tendsto (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    simpa [r] using tendsto_const_nhds.sub hpow
  have hr_sum : Summable (fun j ↦ 1 - r j ^ 2) := by
    have hgeom : Summable (fun j : ℕ ↦ 2 * (2⁻¹ : ℝ) ^ (j + 2)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 2)).mul_left 2
    refine hgeom.of_nonneg_of_le
      (fun j ↦ sub_nonneg.mpr (by nlinarith [hr_pos j, hr_lt j])) fun j ↦ ?_
    dsimp [r]
    have hnn : 0 ≤ ((2⁻¹ : ℝ) ^ (j + 2)) ^ 2 := sq_nonneg _
    linarith [show 1 - (1 - (2⁻¹ : ℝ) ^ (j + 2)) ^ 2 =
      2 * (2⁻¹ : ℝ) ^ (j + 2) - ((2⁻¹ : ℝ) ^ (j + 2)) ^ 2 by ring]
  refine ⟨hr_pos, hr_lt, hr_lim, hr_sum, fun T lam g hlam hsingle A B hframe ↦ ?_⟩
  exact thm_4_3_diverges_of_isHilbertFrame hr_pos hr_lt hlam hsingle hframe hr_sum

end Necessity

end Papers.arxiv_2610_19545
