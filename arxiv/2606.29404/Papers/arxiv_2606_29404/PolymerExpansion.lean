module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.SubsetUrsell
public import Papers.arxiv_2606_29404.PolymerFactorization
public import Papers.arxiv_2606_29404.PolymerConnectedGraphs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Polymer Dobrushin-Sokal Criterion (Theorem 2.4) and Corollary 2.5

This module formalizes Theorem 2.4 (`\label{thm:dobrushin-sokal-polymer}`) and Corollary 2.5
(`\label{cor:gallavotti-miracle-sole-robinson-refined}`) from `arXiv:2606.29404v1` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».dobrushin_sokal_polymer`: Theorem 2.4 establishing polymer
  factorization, exponential convergence, non-vanishing, and quantitative bounds on
  $\Xi_\Lambda(w)$ and $\Omega_\Lambda(w)$.
* `Papers.«arxiv-2606.29404».dobrushin_sokal_polymer_expanded`: Theorem 2.4 augmented with the
  connected-graph tuple expansion (with the Case-1 overlap indicator repair `HasCommonSite`).
* `Papers.«arxiv-2606.29404».gallavotti_miracle_sole_robinson_refined`,
  `Papers.«arxiv-2606.29404».gallavotti_miracle_sole_robinson_refined_expanded`: Corollary 2.5
  reducing the $D_A / A$ exponential criterion to Theorem 2.4.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 2.7--2.8 (`\label{thm:dobrushin-sokal-polymer}`,
  `\label{cor:gallavotti-miracle-sole-robinson-refined}`) and Subsection 5.4 (proof of Theorem 2.4).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

private lemma inducedPolymerWeight_gk_of_polymer_cond {X : Type*} {V : Potential X}
    (hV0 : ∀ x : X, V (diracConfig x) = 0) {z : X → ℂ} {A α : X → ℝ}
    (hA : ∀ x : X, 0 ≤ A x) (hα : ∀ x : X, 0 ≤ α x)
    (hcond1 : ∀ x : X, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤ ENNReal.ofReal (A x))
    (hcond2 : ∀ x : X, ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x)) :
    let α' : X → ℝ := fun x ↦ (ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹)).toReal
    (∀ x : X, 0 ≤ α' x ∧ α' x ≤ α x) ∧
    (∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖inducedPolymerWeight V z P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α' y)) P.1.1 ≤
        ENNReal.ofReal (α' x)) := by
  classical
  intro α'
  have hα'_ofReal : ∀ x : X,
      ENNReal.ofReal (α' x) = ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) := fun x ↦ by
    have hlt : ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) < ⊤ :=
      (hcond2 x).trans_lt ENNReal.ofReal_lt_top
    exact ENNReal.ofReal_toReal hlt.ne
  have hα'_bounds : ∀ x : X, 0 ≤ α' x ∧ α' x ≤ α x := fun x ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (hα x), hα'_ofReal x]
    exact hcond2 x
  let ζ : X → ℝ := fun x ↦ ‖z x / (1 + z x)‖ * (1 + α' x)
  have hζ_nn : ∀ x : X, 0 ≤ ζ x := fun x ↦
    mul_nonneg (norm_nonneg _) (by linarith [(hα'_bounds x).1])
  have hζ_ofReal : ∀ x : X,
      ENNReal.ofReal (ζ x) = ‖z x / (1 + z x)‖ₑ * ENNReal.ofReal (1 + α' x) := fun x ↦ by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hkey_id : ∀ x : X,
      ENNReal.ofReal (1 + α' x) * gammaProd V A x =
        (1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x) := fun x ↦ by
    rw [ENNReal.ofReal_add zero_le_one (hα'_bounds x).1, ENNReal.ofReal_one, hα'_ofReal x]
    have hΓ1 : 1 ≤ gammaProd V A x := one_le_gammaProd V A x
    by_cases hΓ_top : gammaProd V A x = ⊤
    · rw [hΓ_top, ENNReal.inv_top, tsub_zero, mul_one, ENNReal.mul_top (by positivity),
        ENNReal.top_sub ENNReal.ofReal_ne_top]
    · lift gammaProd V A x to ℝ≥0 using hΓ_top with g
      lift ENNReal.ofReal (A x) to ℝ≥0 using ENNReal.ofReal_ne_top with a
      have hg1 : (1 : ℝ≥0) ≤ g := by exact_mod_cast hΓ1
      have hg0 : g ≠ 0 := (zero_lt_one.trans_le hg1).ne'
      have hsub1 : (1 - (g : ℝ≥0∞)⁻¹) * (g : ℝ≥0∞) = ((g - 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.sub_mul (fun _ _ ↦ ENNReal.coe_ne_top), one_mul,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hg0) ENNReal.coe_ne_top,
          ← ENNReal.coe_one, ← ENNReal.coe_sub]
      calc (1 + (a : ℝ≥0∞) * (1 - (g : ℝ≥0∞)⁻¹)) * (g : ℝ≥0∞)
          = (g : ℝ≥0∞) + (a : ℝ≥0∞) * ((1 - (g : ℝ≥0∞)⁻¹) * (g : ℝ≥0∞)) := by
              rw [add_mul, one_mul, mul_assoc]
        _ = ((g + a * (g - 1) : ℝ≥0) : ℝ≥0∞) := by
              rw [hsub1, ← ENNReal.coe_mul, ← ENNReal.coe_add]
        _ = (((1 + a) * g - a : ℝ≥0) : ℝ≥0∞) := by
              congr 1
              apply NNReal.eq
              rw [NNReal.coe_sub (by
                calc a = a * 1 := (mul_one a).symm
                  _ ≤ (1 + a) * g := mul_le_mul' le_add_self hg1),
                NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hg1,
                NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
              ring
        _ = (1 + (a : ℝ≥0∞)) * (g : ℝ≥0∞) - (a : ℝ≥0∞) := by
              rw [ENNReal.coe_sub, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
  have hζ_cond : ∀ x : X, ENNReal.ofReal (ζ x) * gammaProd V A x ≤ ENNReal.ofReal (A x) :=
    fun x ↦ by
      rw [hζ_ofReal x, mul_assoc, hkey_id x]
      exact hcond1 x
  refine ⟨hα'_bounds, fun x ↦ ?_⟩
  have hsub := (dobrushin_sokal_subsets_sdiff_singleton hV0 hζ_nn hA hζ_cond x).1
  have hbound : ENNReal.ofReal (ζ x) * (gammaProd V A x - 1) ≤ ENNReal.ofReal (α' x) := by
    rw [hα'_ofReal x]
    by_cases hΓ_top : gammaProd V A x = ⊤
    · rw [hΓ_top, ENNReal.inv_top, tsub_zero, mul_one]
      have hζ0 : ENNReal.ofReal (ζ x) * ⊤ ≤ ENNReal.ofReal (A x) := hΓ_top ▸ hζ_cond x
      by_cases hζz : ENNReal.ofReal (ζ x) = 0
      · rw [hζz, zero_mul]; exact zero_le
      · rw [ENNReal.mul_top hζz] at hζ0
        exact absurd (le_antisymm le_top hζ0) ENNReal.ofReal_ne_top
    · have hΓ1 : 1 ≤ gammaProd V A x := one_le_gammaProd V A x
      have hfac : gammaProd V A x - 1 = gammaProd V A x * (1 - (gammaProd V A x)⁻¹) := by
        lift gammaProd V A x to ℝ≥0 using hΓ_top with g
        have hg1 : (1 : ℝ≥0) ≤ g := by exact_mod_cast hΓ1
        have hg0 : g ≠ 0 := (zero_lt_one.trans_le hg1).ne'
        rw [mul_comm, ENNReal.sub_mul (fun _ _ ↦ ENNReal.coe_ne_top), one_mul,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hg0) ENNReal.coe_ne_top]
      rw [hfac, ← mul_assoc]
      exact mul_le_mul_left (hζ_cond x) _
  have htsum_eq : ∑' P : {P : Polymer X // x ∈ P.1},
        ‖inducedPolymerWeight V z P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α' y)) P.1.1 =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ := by
    let fP : {P : Polymer X // x ∈ P.1} → ℝ≥0∞ := fun P ↦
      ‖inducedPolymerWeight V z P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α' y)) P.1.1
    let fS : {S : Finset X // x ∈ S ∧ S ≠ {x}} → ℝ≥0∞ := fun S ↦
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ
    have hcard_of_ne : ∀ {S : Finset X}, x ∈ S → S ≠ {x} → 2 ≤ S.card := fun {S} hxS hne ↦ by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
      have hne1 : S.card ≠ 1 := fun h1' ↦ by
        rcases Finset.card_eq_one.mp h1' with ⟨y, hy⟩
        have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxS)
        exact hne (hxy ▸ hy)
      lia
    have hterm_eq : ∀ S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        fP ⟨⟨S.1, ⟨x, S.2.1⟩⟩, S.2.1⟩ = fS S := fun S ↦ by
      dsimp only [fP, fS]
      have hcard2 := hcard_of_ne S.2.1 S.2.2
      have hw_val : inducedPolymerWeight V z ⟨S.1, ⟨x, S.2.1⟩⟩ =
          finsetPow (fun y ↦ z y / (1 + z y)) S.1 * ursellFun V (finsetConfig S.1) := by
        rw [inducedPolymerWeight_apply]; simp only [hcard2, ↓reduceIte]
      have hprod_enorm : ‖∏ y ∈ S.1, z y / (1 + z y)‖ₑ = ∏ y ∈ S.1, ‖z y / (1 + z y)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_prod,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.prod_congr rfl fun _ _ ↦ ofReal_norm _
      rw [hw_val, eNorm_mul, finsetPow_def, finsetPow_def, finsetPow_def,
        hprod_enorm, mul_right_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun y _ ↦ (hζ_ofReal y).symm
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun (S : Function.support fS) ↦
        (⟨⟨S.1.1, ⟨x, S.1.2.1⟩⟩, S.1.2.1⟩ : {P : Polymer X // x ∈ P.1}))
      (fun S₁ S₂ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun P : {P : Polymer X // x ∈ P.1} ↦ P.1.1) h)))
      (fun P hP ↦ by
        have hne : P.1.1 ≠ {x} := by
          intro hsing
          have hcard : ¬ 2 ≤ P.1.1.card := by simp [hsing]
          have hw0 : inducedPolymerWeight V z P.1 = 0 := by
            rw [inducedPolymerWeight_apply]; simp only [hcard, ↓reduceIte]
          have hf0 : fP P = 0 := by simp [fP, hw0]
          exact hP hf0
        have hSmem :
            (⟨P.1.1, P.2, hne⟩ : {S : Finset X // x ∈ S ∧ S ≠ {x}}) ∈ Function.support fS := by
          have heq := hterm_eq ⟨P.1.1, P.2, hne⟩
          have hP' : (⟨⟨P.1.1, ⟨x, P.2⟩⟩, P.2⟩ : {P : Polymer X // x ∈ P.1}) = P :=
            Subtype.ext (Subtype.ext rfl)
          rw [hP'] at heq
          intro hzero
          exact hP (heq.trans hzero)
        exact ⟨⟨⟨P.1.1, P.2, hne⟩, hSmem⟩, Subtype.ext (Subtype.ext rfl)⟩)
      fun S ↦ hterm_eq S.1
  exact htsum_eq.le.trans (hsub.trans hbound)

private lemma dobrushinR_mono_le {X : Type*} {r α r' α' : X → ℝ} (hp : IsDobrushinPair r α)
    (hp' : IsDobrushinPair r' α') (hα : ∀ x, α' x ≤ α x) (x : X) :
    r' x ≤ r x := by
  have hr := (isDobrushinPair_iff.mp hp x).2
  have hr' := (isDobrushinPair_iff.mp hp' x).2
  have h1 : 0 < 1 + α' x := by linarith [hp'.alpha_nonneg x]
  have h2 : 0 < 1 + α x := by linarith [hp.alpha_nonneg x]
  rw [hr', hr, div_le_div_iff₀ h1 h2]
  nlinarith [hα x]

private lemma isWeightFinite_of_le_weight {X : Type*} {r r' : X → ℝ} {Λ : Set X}
    (hr' : ∀ x ∈ Λ, 0 ≤ r' x) (hle : ∀ x ∈ Λ, r' x ≤ r x) (hΛ : IsWeightFinite r Λ) :
    IsWeightFinite r' Λ := by
  rw [isWeightFinite_iff] at hΛ ⊢
  refine ⟨hr', ?_⟩
  exact ((tsum_le_tsum fun x : Λ ↦ ENNReal.ofReal_le_ofReal (hle x.1 x.2)).trans_lt hΛ.2)

/-- Theorem 2.4 (`\label{thm:dobrushin-sokal-polymer}`): multi-body Dobrushin-Sokal polymer
convergence criterion. Under $V(\delta_x) = 0$, $z(x) \ne -1$, and the coupled inequalities
$|\frac{z}{1 + z}| ((1 + A)\Gamma_A - A) \le A$ and $A (1 - \Gamma_A^{-1}) \le \alpha$ for
$A : \mathbb X \to \mathbb R_+$, the polymer partition function $\Xi_\Lambda(w)$ and polymer
Mayer series $\Omega_\Lambda(w)$ satisfy all Gruber-Kunz bounds on every $r$-finite reference
volume $\Lambda \subseteq \mathbb X$, and additionally
$Z_\Lambda(z) / (1 + z)^\Lambda = \Xi_\Lambda(w) = \exp(\Omega_\Lambda(w)) \ne 0$ whenever
$\Lambda$ is also $|z|$-finite. -/
theorem dobrushin_sokal_polymer {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (hV0 : ∀ x : X, V (diracConfig x) = 0) {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1)
    {r α : X → ℝ} (hp : IsDobrushinPair r α) {A : X → ℝ} (hA : ∀ x : X, 0 ≤ A x)
    (hcond1 : ∀ x : X, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤ ENNReal.ofReal (A x))
    (hcond2 : ∀ x : X, ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x)) :
    let w := inducedPolymerWeight V z
    (∀ {Λ : Set X}, IsWeightFinite r Λ →
      (0 < ∏' x : Λ, (1 - r x.1) ∧
        ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
        ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
        ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
      (‖polymerMayerSeries w Λ‖ₑ ≤
          poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
        poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) =
          ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
          ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
      (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
        polymerPartitionFun w Λ ≠ 0)) ∧
    (∀ {Λ : Set X}, IsWeightFinite (fun x ↦ ‖z x‖) Λ → IsWeightFinite r Λ →
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) = polymerPartitionFun w Λ ∧
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) = Complex.exp (polymerMayerSeries w Λ) ∧
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) ≠ 0) := by
  intro w
  let α' : X → ℝ := fun x ↦ (ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹)).toReal
  let r' : X → ℝ := dobrushinR α'
  obtain ⟨hα'_bd, hGK'⟩ :=
    inducedPolymerWeight_gk_of_polymer_cond hV0 hA hp.alpha_nonneg hcond1 hcond2
  have hp' : IsDobrushinPair r' α' := isDobrushinPair_dobrushinR (fun x ↦ (hα'_bd x).1)
  have hr'_le : ∀ x : X, r' x ≤ r x := fun x ↦ dobrushinR_mono_le hp hp' (fun y ↦ (hα'_bd y).2) x
  have hpart1 : ∀ {Λ : Set X}, IsWeightFinite r Λ →
      (0 < ∏' x : Λ, (1 - r x.1) ∧
        ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
        ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
        ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
      (‖polymerMayerSeries w Λ‖ₑ ≤
          poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
        poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) =
          ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
          ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
      (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
        polymerPartitionFun w Λ ≠ 0) := by
    intro Λ hΛ
    have hΛ' : IsWeightFinite r' Λ :=
      isWeightFinite_of_le_weight (fun x _ ↦ hp'.r_nonneg x) (fun x _ ↦ hr'_le x) hΛ
    obtain ⟨⟨_, hsub', hneg_le, hnorm_le, hpos', _⟩, ⟨hΩ1, hΩ2, hΩ3', _⟩, hexp⟩ :=
      gruber_kunz hp' hGK' hΛ'
    have hsub_le : ∏' x : Λ, (1 - r x.1) ≤ ∏' x : Λ, (1 - r' x.1) := by
      have hlog_le : ∑' x : Λ, Real.log (1 - r x.1) ≤ ∑' x : Λ, Real.log (1 - r' x.1) := by
        have hs1 : Summable (fun x : Λ ↦ Real.log (1 - r x.1)) := by
          simpa using hΛ.summable_neg_log_one_sub.neg
        have hs2 : Summable (fun x : Λ ↦ Real.log (1 - r' x.1)) := by
          simpa using hΛ'.summable_neg_log_one_sub.neg
        exact hs1.tsum_le_tsum (fun x ↦ Real.log_le_log (sub_pos.mpr (hp.r_lt_one x.1))
          (by linarith [hr'_le x.1])) hs2
      rw [hΛ.tprod_one_sub_eq_exp_tsum_log (fun x _ ↦ hp.r_lt_one x),
        hΛ'.tprod_one_sub_eq_exp_tsum_log (fun x _ ↦ hp'.r_lt_one x)]
      exact Real.exp_le_exp.mpr hlog_le
    have hadd_le : ∏' x : Λ, (1 + r' x.1) ≤ ∏' x : Λ, (1 + r x.1) := by
      refine le_of_tendsto_of_tendsto hΛ'.multipliable_one_add.hasProd
        hΛ.multipliable_one_add.hasProd (Filter.Eventually.of_forall fun F ↦ ?_)
      classical
      dsimp only
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (by linarith [hr'_le a.1]) ih
          (Finset.prod_nonneg fun x _ ↦ by linarith [hp'.r_nonneg x.1])
          (by linarith [hp.r_nonneg a.1])
    have hlog_enn_le : ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r' x.1)) ≤
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) :=
      tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal (neg_le_neg
        (Real.log_le_log (sub_pos.mpr (hp.r_lt_one x.1)) (by linarith [hr'_le x.1])))
    exact ⟨⟨hΛ.tprod_one_sub_pos (fun x _ ↦ hp.r_lt_one x), hsub_le.trans hsub', hneg_le,
      hnorm_le, hpos'.trans hadd_le,
      (isWeightFinite_iff_tprod_one_add_lt_top (fun x _ ↦ hp.r_nonneg x)).mp hΛ⟩,
      ⟨hΩ1, hΩ2, hΩ3'.trans hlog_enn_le, hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top⟩, hexp⟩
  refine ⟨hpart1, fun {Λ} hz_fin hr_fin ↦ ?_⟩
  have hΛ' : IsWeightFinite r' Λ :=
    isWeightFinite_of_le_weight (fun x _ ↦ hp'.r_nonneg x) (fun x _ ↦ hr'_le x) hr_fin
  have hfac := (volPartitionFun_eq_tprod_mul_polymerPartitionFun hV hV0 hz1 hp' hGK' hz_fin hΛ').1
  have hprod_ne : (∏' x : Λ, (1 + z x.1)) ≠ 0 :=
    hz_fin.tprod_one_add_ne_zero fun x _ ↦ hz1 x
  have hdiv : volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) = polymerPartitionFun w Λ := by
    rw [hfac, mul_div_cancel_left₀ _ hprod_ne]
  obtain ⟨_, _, hexp, hne0⟩ := hpart1 hr_fin
  exact ⟨hdiv, hdiv.trans hexp, hdiv.symm ▸ hne0⟩

/-- Theorem 2.4 (`\label{thm:dobrushin-sokal-polymer}`) including the repaired connected-graph
tuple expansion (display at line 405, using `HasCommonSite` for
$-\mathbf 1_{\{\bigcap_{j \in e} P_j \ne \varnothing\}}$ matching Subsection 2.6, line 364). -/
theorem dobrushin_sokal_polymer_expanded {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (hV0 : ∀ x : X, V (diracConfig x) = 0) {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1)
    {r α : X → ℝ} (hp : IsDobrushinPair r α) {A : X → ℝ} (hA : ∀ x : X, 0 ≤ A x)
    (hcond1 : ∀ x : X, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤ ENNReal.ofReal (A x))
    (hcond2 : ∀ x : X, ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hz_fin : IsWeightFinite (fun x ↦ ‖z x‖) Λ) (hr_fin : IsWeightFinite r Λ) :
    let w := inducedPolymerWeight V z
    volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) =
      Complex.exp (∑' m : ℕ+, ((m : ℕ).factorial : ℂ)⁻¹ *
        ∑' Ps : Fin m → polymersIn Λ,
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0) ∧
    volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) ≠ 0 := by
  intro w
  let α' : X → ℝ := fun x ↦ (ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹)).toReal
  let r' : X → ℝ := dobrushinR α'
  obtain ⟨hα'_bd, hGK'⟩ :=
    inducedPolymerWeight_gk_of_polymer_cond hV0 hA hp.alpha_nonneg hcond1 hcond2
  have hp' : IsDobrushinPair r' α' := isDobrushinPair_dobrushinR (fun x ↦ (hα'_bd x).1)
  have hr'_le : ∀ x : X, r' x ≤ r x := fun x ↦ dobrushinR_mono_le hp hp' (fun y ↦ (hα'_bd y).2) x
  have hΛ' : IsWeightFinite r' Λ :=
    isWeightFinite_of_le_weight (fun x _ ↦ hp'.r_nonneg x) (fun x _ ↦ hr'_le x) hr_fin
  obtain ⟨_, h2⟩ := dobrushin_sokal_polymer hV hV0 hz1 hp hA hcond1 hcond2
  obtain ⟨_, hexp, hne0⟩ := h2 hz_fin hr_fin
  rw [← polymerMayerSeries_eq_tsum_pnat hp' hGK' hΛ']
  exact ⟨hexp, hne0⟩

/-- Corollary 2.5 (`\label{cor:gallavotti-miracle-sole-robinson-refined}`): refined
Gallavotti-Miracle-Sole-Robinson exponential criterion. For $A : \mathbb X \to [1, \infty)$
satisfying $|\frac{z}{1 + z}| ((1 + A) e^{D_A / A} - A) \le A$ and
$A (1 - e^{-D_A / A}) \le \alpha$, all conclusions of Theorem 2.4 hold. -/
theorem gallavotti_miracle_sole_robinson_refined {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x : X, V (diracConfig x) = 0)
    {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1) {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {A : X → ℝ} (hA : ∀ x : X, 1 ≤ A x)
    (hcond1 : ∀ x : X, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) *
        expENNReal (potentialNormSite V A x / ENNReal.ofReal (A x)) - ENNReal.ofReal (A x)) ≤
      ENNReal.ofReal (A x))
    (hcond2 : ∀ x : X, ENNReal.ofReal (A x) *
      (1 - expNegENNReal (potentialNormSite V A x / ENNReal.ofReal (A x))) ≤ ENNReal.ofReal (α x)) :
    let w := inducedPolymerWeight V z
    (∀ {Λ : Set X}, IsWeightFinite r Λ →
      (0 < ∏' x : Λ, (1 - r x.1) ∧
        ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
        ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
        polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
        ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
      (‖polymerMayerSeries w Λ‖ₑ ≤
          poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
        poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
            (fun n ↦ ‖polymerUrsell n‖ₑ) =
          ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
          ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
      (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
        polymerPartitionFun w Λ ≠ 0)) ∧
    (∀ {Λ : Set X}, IsWeightFinite (fun x ↦ ‖z x‖) Λ → IsWeightFinite r Λ →
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) = polymerPartitionFun w Λ ∧
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) = Complex.exp (polymerMayerSeries w Λ) ∧
      volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) ≠ 0) :=
  dobrushin_sokal_polymer hV hV0 hz1 hp (fun x ↦ zero_le_one.trans (hA x))
    (fun x ↦ (mul_le_mul_right (tsub_le_tsub_right
      (mul_le_mul_right (gammaProd_le_expENNReal_potentialNormSite V hA x) _) _) _).trans
      (hcond1 x))
    (fun x ↦ (mul_le_mul_right (one_sub_inv_gammaProd_le V hA x) _).trans (hcond2 x))

/-- Corollary 2.5 (`\label{cor:gallavotti-miracle-sole-robinson-refined}`) with the repaired
connected-graph tuple expansion. -/
theorem gallavotti_miracle_sole_robinson_refined_expanded {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x : X, V (diracConfig x) = 0)
    {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1) {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {A : X → ℝ} (hA : ∀ x : X, 1 ≤ A x)
    (hcond1 : ∀ x : X, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) *
        expENNReal (potentialNormSite V A x / ENNReal.ofReal (A x)) - ENNReal.ofReal (A x)) ≤
      ENNReal.ofReal (A x))
    (hcond2 : ∀ x : X, ENNReal.ofReal (A x) *
      (1 - expNegENNReal (potentialNormSite V A x / ENNReal.ofReal (A x))) ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hz_fin : IsWeightFinite (fun x ↦ ‖z x‖) Λ) (hr_fin : IsWeightFinite r Λ) :
    let w := inducedPolymerWeight V z
    volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) =
      Complex.exp (∑' m : ℕ+, ((m : ℕ).factorial : ℂ)⁻¹ *
        ∑' Ps : Fin m → polymersIn Λ,
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0) ∧
    volPartitionFun V z Λ / (∏' x : Λ, (1 + z x.1)) ≠ 0 :=
  dobrushin_sokal_polymer_expanded hV hV0 hz1 hp (fun x ↦ zero_le_one.trans (hA x))
    (fun x ↦ (mul_le_mul_right (tsub_le_tsub_right
      (mul_le_mul_right (gammaProd_le_expENNReal_potentialNormSite V hA x) _) _) _).trans
      (hcond1 x))
    (fun x ↦ (mul_le_mul_right (one_sub_inv_gammaProd_le V hA x) _).trans (hcond2 x))
    hz_fin hr_fin

end Papers.arxiv_2606_29404
