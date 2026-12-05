module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_19829.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Papers.arxiv_2609_19829.HarmonicLemmas
import Papers.arxiv_2609_19829.NevanlinnaSFT

/-!
# Three-Value and Two-Value Harmonic Multiplicity Lemmas for `arXiv:2609.19829v1`

Formalization of the harmonic multiplicity equivalence under the Liouville affine reduction
(`eq: hequivf`) and of Lemmas 2.7 (`threevaluelemma`) and 2.9 (`twovalueharmonic`) in Section 2 of
Gopal Datt and Ritesh Pal, *On φ-Normality of Harmonic Mappings and Their Families*
(`arXiv:2609.19829v1`):

* `hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_liouville`,
  `exists_liouville_multiplicity_equiv`, and
  `hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_add_conj`: equivalence between
  harmonic zero multiplicity of `f` at `a` and holomorphic zero multiplicity of `h` at `a*`.
* `threevaluelemma`, `threevaluelemma_triple`, `threevaluelemma_add_conj`,
  `threevaluelemma_add_conj_deriv`: Lemma 2.7 (`threevaluelemma`).
* `twovalueharmonic`, `twovalueharmonic_pair`, `twovalueharmonic_add_conj`:
  Lemma 2.9 (`twovalueharmonic`).
-/

namespace Papers.arxiv_2609_19829

open Complex Filter Set Topology InnerProductSpace

public section

/-! ### Multiplicity Equivalence under the Liouville Reduction -/

private lemma harmonicOnNhd_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z)) :
    HarmonicOnNhd f Set.univ := fun z _ ↦
  (harmonicAt_congr_nhds (Filter.Eventually.of_forall hfg)).mpr
    ((hh z (mem_univ z)).harmonicAt.add (hg z (mem_univ z)).harmonicAt_conj)

private lemma liouville_affine_value_iff {f h g : ℂ → ℂ} {c : ℂ}
    (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hc : ‖c‖ < 1) (hg_eq : ∀ z, g z = c * (h z - h 0)) (a z : ℂ) :
    f z = a ↔
      h z = (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
        ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
  let d : ℂ := 1 - ((‖c‖ ^ 2 : ℝ) : ℂ)
  have hd_real : (1 : ℝ) - ‖c‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg c]
  have hd_ne : d ≠ 0 := by
    rw [show d = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) by simp [d]]
    exact_mod_cast hd_real
  have hd_conj : starRingEnd ℂ d = d := by
    simp only [d, map_sub, map_one, Complex.conj_ofReal]
  have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  let L : ℂ → ℂ := fun u ↦ u + starRingEnd ℂ c * starRingEnd ℂ u
  let L_inv : ℂ → ℂ := fun v ↦ (v - starRingEnd ℂ c * starRingEnd ℂ v) / d
  have hL_inv (v : ℂ) : L (L_inv v) = v := by
    have hc1 : starRingEnd ℂ ((v - starRingEnd ℂ c * starRingEnd ℂ v) / d) =
        (starRingEnd ℂ v - c * v) / d := by
      simp only [map_div₀, map_sub, map_mul, Complex.conj_conj, hd_conj]
    have hc2 : L (L_inv v) = ((1 - starRingEnd ℂ c * c) * v) / d := by
      simp only [L, L_inv]
      rw [hc1]
      ring
    rw [hc2, hcc]
    exact mul_div_cancel_left₀ v hd_ne
  have hinv_L (u : ℂ) : L_inv (L u) = u := by
    have hc1 : starRingEnd ℂ (u + starRingEnd ℂ c * starRingEnd ℂ u) =
        starRingEnd ℂ u + c * u := by
      simp only [map_add, map_mul, Complex.conj_conj]
    have hc2 : L_inv (L u) = ((1 - starRingEnd ℂ c * c) * u) / d := by
      simp only [L_inv, L]
      rw [hc1]
      ring
    rw [hc2, hcc]
    exact mul_div_cancel_left₀ u hd_ne
  let S : ℂ → ℂ := fun w ↦
    (w - starRingEnd ℂ (c * w) + starRingEnd ℂ (c * h 0) - ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / d
  have hS_eq : S a = h 0 + L_inv (a - h 0) := by
    have hnum : d * h 0 + (a - h 0 - starRingEnd ℂ c * starRingEnd ℂ (a - h 0)) =
        a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) - ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0 := by
      simp only [d, map_sub, map_mul]
      ring
    dsimp only [S, L_inv]
    rw [← hnum, add_div, mul_div_cancel_left₀ _ hd_ne]
  have hf_eq : f z = h 0 + L (h z - h 0) := by
    rw [hfg z, hg_eq z]
    simp only [L, map_mul]
    ring
  change f z = a ↔ h z = S a
  rw [hf_eq, hS_eq]
  constructor
  · intro hz
    have h1 : L (h z - h 0) = a - h 0 := by linear_combination hz
    have h2 : h z - h 0 = L_inv (a - h 0) := by rw [← h1, hinv_L]
    linear_combination h2
  · intro hz
    have h1 : h z - h 0 = L_inv (a - h 0) := by linear_combination hz
    rw [h1, hL_inv]
    ring

/-- **Multiplicity equivalence under the Liouville affine map (`eq: hequivf`)**: if an entire
harmonic mapping `f = h + conj g` satisfies the Liouville relation `g z = c * (h z - h 0)` with
`‖c‖ < 1`, then for every `a : ℂ` and `m : ℕ`, `f - a` has harmonic multiplicity `≥ m` everywhere
if and only if `h - a*` has holomorphic multiplicity `≥ m` everywhere, where
`a* = (a - conj (c * a) + conj (c * h 0) - ‖c‖^2 * h 0) / (1 - ‖c‖^2)`. -/
theorem hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_liouville
    {f h g : ℂ → ℂ} {c : ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hc : ‖c‖ < 1) (hg_eq : ∀ z, g z = c * (h z - h 0)) (a : ℂ) (m : ℕ) :
    HasHarmonicZeroMultiplicityGe f Set.univ a m ↔
      HasZeroMultiplicityGe h Set.univ
        ((a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
          ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ))) m := by
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh z (mem_univ z)).differentiableAt
  have hg_fun : g = fun w ↦ c * (h w - h 0) := funext hg_eq
  have hdg_fun : deriv g = fun w ↦ c * deriv h w := by
    ext w
    have hd : HasDerivAt g (c * deriv h w) w := by
      rw [hg_fun]
      exact ((hh_diff w).hasDerivAt.sub_const (h 0)).const_mul c
    exact hd.deriv
  have hequiv : ∀ z : ℂ, f z = a ↔
      h z = (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
        ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ)) :=
    liouville_affine_value_iff hfg hc hg_eq a
  have hiter : ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ,
      harmonicAnalyticDeriv f i z = iteratedDeriv i h z ∧
      harmonicCoanalyticDeriv f i z = c * iteratedDeriv i h z := by
    intro i hi z
    have heq_nhds : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      Filter.Eventually.of_forall hfg
    refine ⟨harmonicAnalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z))
      heq_nhds hi, ?_⟩
    rw [harmonicCoanalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z)) heq_nhds hi]
    cases i with
    | zero => omega
    | succ k =>
        rw [iteratedDeriv_succ', hdg_fun, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
  rw [hasHarmonicZeroMultiplicityGe_iff, hasZeroMultiplicityGe_iff]
  constructor
  · intro hmul z hz hza i hi him
    have h1 := hmul z hz ((hequiv z).mpr hza) i hi him
    rw [(hiter i hi z).1] at h1
    exact h1.1
  · intro hmul z hz hfa i hi him
    have h1 := hmul z hz ((hequiv z).mp hfa) i hi him
    rw [(hiter i hi z).1, (hiter i hi z).2, h1, mul_zero]
    exact ⟨rfl, rfl⟩

/-- Existential Liouville reduction (`eq: hequivf`) for an entire sense-preserving harmonic mapping
`f`: produces a non-constant entire holomorphic function `h` and a bijection `S : ℂ → ℂ` equating
harmonic zero multiplicity of `f` at `a` with holomorphic zero multiplicity of `h` at `S a`. -/
theorem exists_liouville_multiplicity_equiv {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) (hsp : IsSensePreservingOn f Set.univ) :
    ∃ (h : ℂ → ℂ) (S : ℂ → ℂ),
      Differentiable ℂ h ∧ (¬ ∃ w : ℂ, h = fun _ ↦ w) ∧ Function.Bijective S ∧
        ∀ (a : ℂ) (m : ℕ),
          HasHarmonicZeroMultiplicityGe f Set.univ a m ↔
            HasZeroMultiplicityGe h Set.univ (S a) m := by
  obtain ⟨h, g, c, hh, hg, _, hfg, hc, hg_eq, _, _, hh_nc, _, hbij, _⟩ :=
    liouville_sensePreserving_entire hf hsp
  exact ⟨h, _, fun z ↦ (hh z (mem_univ z)).differentiableAt,
    fun ⟨w, hw⟩ ↦ hh_nc ⟨w, fun z ↦ congrFun hw z⟩, hbij, fun a m ↦
      hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_liouville
        hh hg hfg hc hg_eq a m⟩

/-- Explicit `f = h + conj ∘ g` (`g 0 = 0`) Liouville multiplicity equivalence for a
sense-preserving entire harmonic mapping. -/
theorem hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : g 0 = 0) (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hsp : IsSensePreservingOn f Set.univ) :
    ∃ c : ℂ, ‖c‖ < 1 ∧ (∀ z, g z = c * (h z - h 0)) ∧
      (¬ ∃ w : ℂ, h = fun _ ↦ w) ∧
      let S : ℂ → ℂ := fun a ↦
        (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
          ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ))
      Function.Bijective S ∧
        ∀ (a : ℂ) (m : ℕ),
          HasHarmonicZeroMultiplicityGe f Set.univ a m ↔
            HasZeroMultiplicityGe h Set.univ (S a) m := by
  have hf : HarmonicOnNhd f Set.univ := harmonicOnNhd_of_add_conj hh hg hfg
  obtain ⟨h', g', c, hh', hg', hg'0, hfg', hc, hg'_eq, _, _, hh'_nc, _, hbij, _⟩ :=
    liouville_sensePreserving_entire hf hsp
  have h_eq : h = h' ∧ g = g' := by
    have hpt : ∀ z : ℂ, h z = h' z ∧ g z = g' z := fun z ↦ by
      let R : ℝ := ‖z‖ + 1
      have hR : 0 < R := by positivity
      have hball := eqOn_of_add_conj_eqOn_ball hR
        (hh.mono (subset_univ _)) (hg.mono (subset_univ _))
        (hh'.mono (subset_univ _)) (hg'.mono (subset_univ _))
        (hg0.trans hg'0.symm) (fun w _ ↦ (hfg w).symm.trans (hfg' w))
      have hzR : z ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact ⟨hball.1 hzR, hball.2 hzR⟩
    exact ⟨funext fun z ↦ (hpt z).1, funext fun z ↦ (hpt z).2⟩
  rcases h_eq with ⟨rfl, rfl⟩
  refine ⟨c, hc, hg'_eq, fun ⟨w, hw⟩ ↦ hh'_nc ⟨w, fun z ↦ congrFun hw z⟩, hbij, fun a m ↦ ?_⟩
  exact hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_liouville
    hh hg hfg hc hg'_eq a m

/-- Equivalence between `HasHarmonicZeroMultiplicityGe f Set.univ a 2` and simultaneous vanishing
of `deriv h` and `deriv g` on `f⁻¹(a)` for `f = h + conj ∘ g`. -/
lemma hasHarmonicZeroMultiplicityGe_two_iff_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z)) (a : ℂ) :
    HasHarmonicZeroMultiplicityGe f Set.univ a 2 ↔
      ∀ z : ℂ, f z = a → deriv h z = 0 ∧ deriv g z = 0 := by
  rw [hasHarmonicZeroMultiplicityGe_iff]
  constructor
  · intro hm z hfz
    have h1 := hm z (mem_univ z) hfz 1 le_rfl (by omega)
    have heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      Filter.Eventually.of_forall hfg
    rwa [harmonicAnalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z)) heq le_rfl,
      harmonicCoanalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z)) heq le_rfl,
      iteratedDeriv_one, iteratedDeriv_one] at h1
  · intro hd z _ hfz i hi1 hi2
    obtain rfl : i = 1 := by omega
    have heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      Filter.Eventually.of_forall hfg
    rw [harmonicAnalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z)) heq le_rfl,
      harmonicCoanalyticDeriv_add_conj (hh z (mem_univ z)) (hg z (mem_univ z)) heq le_rfl,
      iteratedDeriv_one, iteratedDeriv_one]
    exact hd z hfz

private lemma encard_harmonic_le_of_equiv {f h S : ℂ → ℂ} {m : ℕ}
    (hS_inj : Function.Injective S)
    (hequiv : ∀ a : ℂ, HasHarmonicZeroMultiplicityGe f Set.univ a m ↔
      HasZeroMultiplicityGe h Set.univ (S a) m) :
    {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a m}.encard ≤
      {b : ℂ | HasZeroMultiplicityGe h Set.univ b m}.encard := by
  have hsub : S '' {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a m} ⊆
      {b : ℂ | HasZeroMultiplicityGe h Set.univ b m} := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hequiv a).mp ha
  rw [← hS_inj.encard_image]
  exact Set.encard_le_encard hsub

/-! ### Lemma 2.7 (`threevaluelemma`) -/

/-- **Lemma 2.7 (`threevaluelemma`)** (`Results_on_harmonic.tex:742-746`): an entire
sense-preserving harmonic mapping `f : ℂ → ℂ` has at most two values `a : ℂ` for which all zeros
of `f - a` have harmonic multiplicity at least `2`. -/
theorem threevaluelemma {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) (hsp : IsSensePreservingOn f Set.univ) :
    {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a 2}.encard ≤ 2 := by
  obtain ⟨h, S, hh_diff, hh_ne, hS_bij, hequiv⟩ := exists_liouville_multiplicity_equiv hf hsp
  exact (encard_harmonic_le_of_equiv hS_bij.injective (fun a ↦ hequiv a 2)).trans
    (atMost_two_multTwo_entire hh_diff hh_ne)

/-- **Lemma 2.7 (`threevaluelemma`)** (`Results_on_harmonic.tex:742-746`, triple form): for any
entire sense-preserving harmonic mapping `f : ℂ → ℂ` and any three pairwise distinct values
`a₁, a₂, a₃ : ℂ`, `f - a₁`, `f - a₂`, and `f - a₃` cannot all have only zeros of harmonic
multiplicity at least `2`. -/
theorem threevaluelemma_triple {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) (hsp : IsSensePreservingOn f Set.univ)
    {a₁ a₂ a₃ : ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ¬ (HasHarmonicZeroMultiplicityGe f Set.univ a₁ 2 ∧
      HasHarmonicZeroMultiplicityGe f Set.univ a₂ 2 ∧
      HasHarmonicZeroMultiplicityGe f Set.univ a₃ 2) := by
  obtain ⟨h, S, hh_diff, hh_ne, hS_bij, hequiv⟩ := exists_liouville_multiplicity_equiv hf hsp
  rintro ⟨ha₁, ha₂, ha₃⟩
  exact atMost_two_multTwo_entire_triple hh_diff hh_ne
    (hS_bij.injective.ne h12) (hS_bij.injective.ne h13) (hS_bij.injective.ne h23)
    ⟨(hequiv a₁ 2).mp ha₁, (hequiv a₂ 2).mp ha₂, (hequiv a₃ 2).mp ha₃⟩

/-- **Lemma 2.7 (`threevaluelemma`)** (`Results_on_harmonic.tex:742-746`, explicit `h + conj g`
form): for an entire sense-preserving harmonic mapping `f = h + conj ∘ g` with `g 0 = 0`, at most
two values `a : ℂ` satisfy `HasHarmonicZeroMultiplicityGe f Set.univ a 2`. -/
theorem threevaluelemma_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : g 0 = 0) (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hsp : IsSensePreservingOn f Set.univ) :
    {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a 2}.encard ≤ 2 := by
  obtain ⟨c, _, _, hh_ne, hS_bij, hequiv⟩ :=
    hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_add_conj hh hg hg0 hfg hsp
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh z (mem_univ z)).differentiableAt
  exact (encard_harmonic_le_of_equiv hS_bij.injective (fun a ↦ hequiv a 2)).trans
    (atMost_two_multTwo_entire hh_diff hh_ne)

/-- **Lemma 2.7 (`threevaluelemma`)** (`Results_on_harmonic.tex:742-746`, derivative form): for an
entire sense-preserving harmonic mapping `f = h + conj ∘ g` with `g 0 = 0`, at most two values
`a : ℂ` have `h'(z) = g'(z) = 0` at every `a`-point `z`. -/
theorem threevaluelemma_add_conj_deriv {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : g 0 = 0) (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hsp : IsSensePreservingOn f Set.univ) :
    {a : ℂ | ∀ z : ℂ, f z = a → deriv h z = 0 ∧ deriv g z = 0}.encard ≤ 2 := by
  have heq : {a : ℂ | ∀ z : ℂ, f z = a → deriv h z = 0 ∧ deriv g z = 0} =
      {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a 2} := by
    ext a
    exact (hasHarmonicZeroMultiplicityGe_two_iff_add_conj hh hg hfg a).symm
  rw [heq]
  exact threevaluelemma_add_conj hh hg hg0 hfg hsp

/-! ### Lemma 2.9 (`twovalueharmonic`) -/

/-- **Lemma 2.9 (`twovalueharmonic`)** (`Results_on_harmonic.tex:797-825`): an entire
sense-preserving harmonic mapping `f : ℂ → ℂ` has at most one value `a : ℂ` for which all zeros
of `f - a` have harmonic multiplicity at least `3`. -/
theorem twovalueharmonic {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) (hsp : IsSensePreservingOn f Set.univ) :
    {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a 3}.encard ≤ 1 := by
  obtain ⟨h, S, hh_diff, hh_ne, hS_bij, hequiv⟩ := exists_liouville_multiplicity_equiv hf hsp
  exact (encard_harmonic_le_of_equiv hS_bij.injective (fun a ↦ hequiv a 3)).trans
    (atMost_one_multThree_entire hh_diff hh_ne)

/-- **Lemma 2.9 (`twovalueharmonic`)** (`Results_on_harmonic.tex:797-825`, pair form): for any
entire sense-preserving harmonic mapping `f : ℂ → ℂ` and any two distinct values `a₁ ≠ a₂`,
`f - a₁` and `f - a₂` cannot both have only zeros of harmonic multiplicity at least `3`. -/
theorem twovalueharmonic_pair {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) (hsp : IsSensePreservingOn f Set.univ)
    {a₁ a₂ : ℂ} (h12 : a₁ ≠ a₂) :
    ¬ (HasHarmonicZeroMultiplicityGe f Set.univ a₁ 3 ∧
      HasHarmonicZeroMultiplicityGe f Set.univ a₂ 3) := by
  obtain ⟨h, S, hh_diff, hh_ne, hS_bij, hequiv⟩ := exists_liouville_multiplicity_equiv hf hsp
  rintro ⟨ha₁, ha₂⟩
  exact atMost_one_multThree_entire_pair hh_diff hh_ne (hS_bij.injective.ne h12)
    ⟨(hequiv a₁ 3).mp ha₁, (hequiv a₂ 3).mp ha₂⟩

/-- **Lemma 2.9 (`twovalueharmonic`)** (`Results_on_harmonic.tex:797-825`, explicit `h + conj g`
form): for an entire sense-preserving harmonic mapping `f = h + conj ∘ g` with `g 0 = 0`, at most
one value `a : ℂ` satisfies `HasHarmonicZeroMultiplicityGe f Set.univ a 3`. -/
theorem twovalueharmonic_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : g 0 = 0) (hfg : ∀ z, f z = h z + starRingEnd ℂ (g z))
    (hsp : IsSensePreservingOn f Set.univ) :
    {a : ℂ | HasHarmonicZeroMultiplicityGe f Set.univ a 3}.encard ≤ 1 := by
  obtain ⟨c, _, _, hh_ne, hS_bij, hequiv⟩ :=
    hasHarmonicZeroMultiplicityGe_iff_hasZeroMultiplicityGe_add_conj hh hg hg0 hfg hsp
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh z (mem_univ z)).differentiableAt
  exact (encard_harmonic_le_of_equiv hS_bij.injective (fun a ↦ hequiv a 3)).trans
    (atMost_one_multThree_entire hh_diff hh_ne)

end

end Papers.arxiv_2609_19829
