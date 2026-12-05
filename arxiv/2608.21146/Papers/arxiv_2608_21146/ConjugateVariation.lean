module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21146.Defs

import Mathlib.Analysis.Complex.Basic
import Papers.arxiv_2608_21146.HardyOscillation

/-!
# Translation, Dilation, and Conjugate-Series $p$-Variation Equivalence

This module formalizes the periodic translation and integer-dilation $p$-variation bounds,
the shifted difference identity for Riemann's function $R$, the dyadic expansion of the
conjugate Fourier series $\widetilde{R}$, and Theorem 1.1
($\Phi \in \mathcal{BV}_p(0, 2) \iff R \in \mathcal{BV}_p(0, 2)$ for all $p \ge 1$) from
Section 1 and Section 2 of Martin Lind, *On the $p$-variation of Riemann's "nondifferentiable''
function* (`arXiv:2608.21146`), under standard Lean axioms.

## Main declarations

- `ePVariationOn_translate_le`, `pVariationSeminorm_translate_le`,
  `hasFinitePVariationOn_translate_iff`: sharp periodic translation bounds on `[0, P]` with
  factor `2` in `ePVariationOn` (`2 ^ (1 / p)` in `pVariationSeminorm`), repairing Eq. `(2.1)`.
- `ePVariationOn_nat_mul_le`, `pVariationSeminorm_nat_mul_le`, `hasFinitePVariationOn_nat_mul`:
  sharp periodic integer-dilation bounds `x ↦ f (m * x)` on `[0, P]` with factor `2 * m - 1`
  in `ePVariationOn` (`(2 * m - 1) ^ (1 / p)` in `pVariationSeminorm`), repairing Eq. `(2.2)`.
- `riemannR_add_half_sub_sub_half`: shifted difference identity Eq. `(2.4)` for `riemannR`.
- `riemannRConj_eq_neg_tsum_dyadic`: dyadic series representation of `riemannRConj`.
- `hasFinitePVariationOn_riemannRConj_of_riemannR`, `not_hasFinitePVariationOn_one_riemannPhi`,
  `not_hasFinitePVariationOn_one_riemannR`, `hasFinitePVariationOn_riemannPhi_iff_riemannR`:
  conjugate-series inheritance for `1 < p`, infinite `1`-variation of `riemannPhi` and
  `riemannR`, and Theorem 1.1 for all `1 ≤ p`.

## Source correspondence

Corresponds to `main__6_.tex`, Section 1 and Section 2:
- Sharp repairs of `(2.1)` and `(2.2)`:
  `ePVariationOn_translate_le`, `pVariationSeminorm_translate_le`,
  `hasFinitePVariationOn_translate_iff`, `ePVariationOn_nat_mul_le`,
  `pVariationSeminorm_nat_mul_le`, `hasFinitePVariationOn_nat_mul`.
- Eq. `(2.4)`: `riemannR_add_half_sub_sub_half`.
- Dyadic expansion of $\widetilde{R}$ in the proof of Theorem 1.1:
  `riemannRConj_eq_neg_tsum_dyadic`.
- Theorem 1.1 (`\label{phi-r-relationTeo}`, Eq. `(1.6)` `\label{equiv}`):
  `hasFinitePVariationOn_riemannRConj_of_riemannR`, `not_hasFinitePVariationOn_one_riemannPhi`,
  `not_hasFinitePVariationOn_one_riemannR`, `hasFinitePVariationOn_riemannPhi_iff_riemannR`.

## Formalization Notes

Equations `(2.1)` and `(2.2)` in `main__6_.tex` are stated with
exact translation invariance and dilation factor `m ^ (1 / p)`, respectively, which do not hold
in general for $p$-variation on `[0, P]` (boundary-straddling increments can contribute an extra
oscillation bound). The sharp factors `2 ^ (1 / p)` and `(2 * m - 1) ^ (1 / p)` proved here
suffice for the dyadic geometric series in Theorem 1.1.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### Periodic translation and integer-dilation bounds -/

section PeriodicVariation

variable {E : Type*} [PseudoEMetricSpace E]

omit [PseudoEMetricSpace E] in
private lemma periodic_reduce_mod {f : ℝ → E} {P : ℝ} (hP : 0 < P)
    (hf : Function.Periodic f P) (x : ℝ) :
    ∃ y ∈ Set.Icc 0 P, f x = f y := by
  let m : ℤ := ⌊x / P⌋
  let y : ℝ := x - (m : ℝ) * P
  have hm_le : (m : ℝ) * P ≤ x := (le_div_iff₀ hP).mp (Int.floor_le (x / P))
  have hm_lt : x < ((m : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))
  have hy0 : 0 ≤ y := sub_nonneg.mpr hm_le
  have hyP : y ≤ P := by dsimp only [y]; linarith
  have hper : f x = f y := by
    have hxy : y + (m : ℝ) * P = x := by dsimp only [y]; ring
    rw [← hxy, hf.int_mul m y]
  exact ⟨y, ⟨hy0, hyP⟩, hper⟩

private lemma periodic_edist_rpow_le_ePVariationOn {p P : ℝ} (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) (a b : ℝ) :
    edist (f a) (f b) ^ p ≤ ePVariationOn p f (Set.Icc 0 P) := by
  obtain ⟨ya, hya, hfa⟩ := periodic_reduce_mod hP hf a
  obtain ⟨yb, hyb, hfb⟩ := periodic_reduce_mod hP hf b
  rw [hfa, hfb]
  exact edist_rpow_le_ePVariationOn hya hyb

private lemma translate_left_sum_le {p P h' : ℝ} {f : ℝ → E} {n : ℕ} {u : ℕ → ℝ}
    (hu_strict : StrictMonoOn u (Set.Iic n)) (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P)
    (hh'_lt : h' < P) :
    let x₀ : ℝ := P - h'
    let S₁ : Finset ℕ := (Finset.range n).filter fun i ↦ u (i + 1) ≤ x₀
    ∑ i ∈ S₁, edist (f (u (i + 1) + h')) (f (u i + h')) ^ p ≤
      ePVariationOn p f (Set.Icc h' P) := by
  intro x₀ S₁
  have hx₀_pos : 0 < x₀ := sub_pos.mpr hh'_lt
  let g : ℝ → E := fun x ↦ f (x + h')
  let u₁ : ℕ → ℝ := fun i ↦ min (u i) x₀
  have hu₁_mono : MonotoneOn u₁ (Set.Iic n) := fun i hi j hj hij ↦
    min_le_min (hu_strict.monotoneOn hi hj hij) le_rfl
  have hu₁_mem : ∀ i ≤ n, u₁ i ∈ Set.Icc 0 x₀ := fun i hi ↦
    ⟨le_min (hu_mem i hi).1 hx₀_pos.le, min_le_right _ _⟩
  have hterm : ∀ i ∈ S₁,
      edist (g (u (i + 1))) (g (u i)) ^ p = edist (g (u₁ (i + 1))) (g (u₁ i)) ^ p := by
    intro i hi
    simp only [S₁, Finset.mem_filter, Finset.mem_range] at hi
    have hlt : u i ≤ u (i + 1) :=
      (hu_strict (Set.mem_Iic.mpr hi.1.le) (Set.mem_Iic.mpr hi.1) (Nat.lt_succ_self i)).le
    have hui : u₁ i = u i := min_eq_left (hlt.trans hi.2)
    have hui1 : u₁ (i + 1) = u (i + 1) := min_eq_left hi.2
    rw [hui, hui1]
  have hcomp : ePVariationOn p g (Set.Icc 0 x₀) ≤ ePVariationOn p f (Set.Icc h' P) := by
    refine ePVariationOn.comp_le_of_monotoneOn f (fun x ↦ x + h')
      (fun _ _ _ _ hxy ↦ add_le_add hxy le_rfl) ?_
    intro x hx
    refine ⟨by linarith [hx.1], ?_⟩
    dsimp only [x₀] at hx
    linarith [hx.2]
  calc ∑ i ∈ S₁, edist (g (u (i + 1))) (g (u i)) ^ p
      = ∑ i ∈ S₁, edist (g (u₁ (i + 1))) (g (u₁ i)) ^ p := Finset.sum_congr rfl hterm
    _ ≤ ∑ i ∈ Finset.range n, edist (g (u₁ (i + 1))) (g (u₁ i)) ^ p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ePVariationOn p g (Set.Icc 0 x₀) :=
        ePVariationOn.sum_le_of_monotoneOn_Iic hu₁_mono fun i hi ↦ hu₁_mem i hi
    _ ≤ ePVariationOn p f (Set.Icc h' P) := hcomp

private lemma translate_right_sum_le {p P h' : ℝ} {f : ℝ → E} (hf : Function.Periodic f P)
    {n : ℕ} {u : ℕ → ℝ} (hu_strict : StrictMonoOn u (Set.Iic n))
    (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P) (hh'_nonneg : 0 ≤ h') :
    let x₀ : ℝ := P - h'
    let S₃ : Finset ℕ := (Finset.range n).filter fun i ↦ x₀ ≤ u i
    ∑ i ∈ S₃, edist (f (u (i + 1) + h')) (f (u i + h')) ^ p ≤
      ePVariationOn p f (Set.Icc 0 h') := by
  intro x₀ S₃
  have hx₀_le : x₀ ≤ P := sub_le_self P hh'_nonneg
  let g : ℝ → E := fun x ↦ f (x + h')
  let u₃ : ℕ → ℝ := fun i ↦ max (u i) x₀
  have hu₃_mono : MonotoneOn u₃ (Set.Iic n) := fun i hi j hj hij ↦
    max_le_max (hu_strict.monotoneOn hi hj hij) le_rfl
  have hu₃_mem : ∀ i ≤ n, u₃ i ∈ Set.Icc x₀ P := fun i hi ↦
    ⟨le_max_right _ _, max_le (hu_mem i hi).2 hx₀_le⟩
  have hterm : ∀ i ∈ S₃,
      edist (g (u (i + 1))) (g (u i)) ^ p = edist (g (u₃ (i + 1))) (g (u₃ i)) ^ p := by
    intro i hi
    simp only [S₃, Finset.mem_filter, Finset.mem_range] at hi
    have hle : u i ≤ u (i + 1) :=
      (hu_strict (Set.mem_Iic.mpr hi.1.le) (Set.mem_Iic.mpr hi.1) (Nat.lt_succ_self i)).le
    have hui : u₃ i = u i := max_eq_left hi.2
    have hui1 : u₃ (i + 1) = u (i + 1) := max_eq_left (hi.2.trans hle)
    rw [hui, hui1]
  let φ₃ : ℝ → ℝ := fun x ↦ x + h' - P
  have hcongr : EqOn g (f ∘ φ₃) (Set.Icc x₀ P) := by
    intro x _
    dsimp only [g, Function.comp_apply, φ₃]
    have harg : x + h' - P + P = x + h' := by ring
    conv_lhs => rw [← harg, hf]
  have hcomp : ePVariationOn p g (Set.Icc x₀ P) ≤ ePVariationOn p f (Set.Icc 0 h') := by
    rw [ePVariationOn.congr hcongr]
    refine ePVariationOn.comp_le_of_monotoneOn f φ₃
      (fun _ _ _ _ hxy ↦ by dsimp only [φ₃]; linarith) ?_
    intro x hx
    dsimp only [φ₃, x₀] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc ∑ i ∈ S₃, edist (g (u (i + 1))) (g (u i)) ^ p
      = ∑ i ∈ S₃, edist (g (u₃ (i + 1))) (g (u₃ i)) ^ p := Finset.sum_congr rfl hterm
    _ ≤ ∑ i ∈ Finset.range n, edist (g (u₃ (i + 1))) (g (u₃ i)) ^ p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ePVariationOn p g (Set.Icc x₀ P) :=
        ePVariationOn.sum_le_of_monotoneOn_Iic hu₃_mono fun i hi ↦ hu₃_mem i hi
    _ ≤ ePVariationOn p f (Set.Icc 0 h') := hcomp

/-- Sharp periodic translation upper bound for `ePVariationOn`: translating a `P`-periodic map
(`0 < P`) on `[0, P]` increases `ePVariationOn p · [0, P]` (`0 < p`) by at most a factor of `2`.
-/
theorem ePVariationOn_translate_le {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) (h : ℝ) :
    ePVariationOn p (fun x ↦ f (x + h)) (Set.Icc 0 P) ≤ 2 * ePVariationOn p f (Set.Icc 0 P) := by
  let m : ℤ := ⌊h / P⌋
  let h' : ℝ := h - (m : ℝ) * P
  have hh'_nonneg : 0 ≤ h' := by
    dsimp only [h']
    linarith [(le_div_iff₀ hP).mp (Int.floor_le (h / P))]
  have hh'_lt : h' < P := by
    dsimp only [h']
    linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (h / P))]
  let g : ℝ → E := fun x ↦ f (x + h')
  have hg_eq : (fun x ↦ f (x + h)) = g := by
    funext x
    dsimp only [g, h']
    have harg : x + (h - (m : ℝ) * P) + (m : ℝ) * P = x + h := by ring
    conv_lhs => rw [← harg, hf.int_mul m]
  rw [hg_eq, ePVariationOn_eq_strictMonoOn hp g (Set.Icc 0 P)]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  let x₀ : ℝ := P - h'
  let S₁ : Finset ℕ := (Finset.range n).filter fun i ↦ u (i + 1) ≤ x₀
  let S₂ : Finset ℕ := (Finset.range n).filter fun i ↦ u i < x₀ ∧ x₀ < u (i + 1)
  let S₃ : Finset ℕ := (Finset.range n).filter fun i ↦ x₀ ≤ u i
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, S₂, Finset.mem_filter] at hi₁ hi₂
    linarith
  have hS₁₃ : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₃
    simp only [S₁, S₃, Finset.mem_filter, Finset.mem_range] at hi₁ hi₃
    have hlt : u i < u (i + 1) :=
      hu_strict (Set.mem_Iic.mpr hi₁.1.le) (Set.mem_Iic.mpr hi₁.1) (Nat.lt_succ_self i)
    linarith
  have hS₂₃ : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro i hi₂ hi₃
    simp only [S₂, S₃, Finset.mem_filter] at hi₂ hi₃
    linarith
  have hpart : Finset.range n = (S₁ ∪ S₃) ∪ S₂ := by
    ext i
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      rcases le_or_gt (u (i + 1)) x₀ with h1 | h1
      · exact Or.inl (Or.inl ⟨hi, h1⟩)
      · rcases lt_or_ge (u i) x₀ with h2 | h2
        · exact Or.inr ⟨hi, h2, h1⟩
        · exact Or.inl (Or.inr ⟨hi, h2⟩)
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hS₁_bound := translate_left_sum_le (p := p) (f := f) hu_strict hu_mem hh'_lt
  have hS₃_bound := translate_right_sum_le (p := p) hf hu_strict hu_mem hh'_nonneg
  have hS₂_card : S₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : u (i + 1) ≤ u j :=
        hu_strict.monotoneOn (Set.mem_Iic.mpr hi.1) (Set.mem_Iic.mpr hj.1.le) hlt
      linarith [hi.2.2, hj.2.1]
    · have hle : u (j + 1) ≤ u i :=
        hu_strict.monotoneOn (Set.mem_Iic.mpr hj.1) (Set.mem_Iic.mpr hi.1.le) hlt
      linarith [hj.2.2, hi.2.1]
  have hS₂_bound :
      ∑ i ∈ S₂, edist (g (u (i + 1))) (g (u i)) ^ p ≤ ePVariationOn p f (Set.Icc 0 P) := by
    calc ∑ i ∈ S₂, edist (g (u (i + 1))) (g (u i)) ^ p
        ≤ ∑ _i ∈ S₂, ePVariationOn p f (Set.Icc 0 P) :=
          Finset.sum_le_sum fun i _ ↦ periodic_edist_rpow_le_ePVariationOn hP hf _ _
      _ = (S₂.card : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by simp
      _ ≤ (1 : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by
          gcongr
          exact_mod_cast hS₂_card
      _ = ePVariationOn p f (Set.Icc 0 P) := one_mul _
  have hS₁₃_bound :
      ∑ i ∈ S₁ ∪ S₃, edist (g (u (i + 1))) (g (u i)) ^ p ≤ ePVariationOn p f (Set.Icc 0 P) := by
    rw [Finset.sum_union hS₁₃]
    calc (∑ i ∈ S₁, edist (g (u (i + 1))) (g (u i)) ^ p) +
            ∑ i ∈ S₃, edist (g (u (i + 1))) (g (u i)) ^ p
        ≤ ePVariationOn p f (Set.Icc h' P) + ePVariationOn p f (Set.Icc 0 h') :=
          add_le_add hS₁_bound hS₃_bound
      _ = ePVariationOn p f (Set.Icc 0 h') + ePVariationOn p f (Set.Icc h' P) := add_comm _ _
      _ ≤ ePVariationOn p f (Set.Icc 0 P) :=
          ePVariationOn_Icc_add_Icc_le f hh'_nonneg hh'_lt.le
  have hdisj13_2 : Disjoint (S₁ ∪ S₃) S₂ := Finset.disjoint_union_left.mpr ⟨hS₁₂, hS₂₃.symm⟩
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p
      = (∑ i ∈ S₁ ∪ S₃, edist (g (u (i + 1))) (g (u i)) ^ p) +
          ∑ i ∈ S₂, edist (g (u (i + 1))) (g (u i)) ^ p := by
        rw [hpart, Finset.sum_union hdisj13_2]
    _ ≤ ePVariationOn p f (Set.Icc 0 P) + ePVariationOn p f (Set.Icc 0 P) :=
        add_le_add hS₁₃_bound hS₂_bound
    _ = 2 * ePVariationOn p f (Set.Icc 0 P) := (two_mul _).symm

/-- Periodic translation invariance of `HasFinitePVariationOn` on `[0, P]` for `0 < p` and `0 < P`.
-/
theorem hasFinitePVariationOn_translate_iff {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) (h : ℝ) :
    HasFinitePVariationOn p (fun x ↦ f (x + h)) (Set.Icc 0 P) ↔
      HasFinitePVariationOn p f (Set.Icc 0 P) := by
  have hback : ∀ {g : ℝ → E}, Function.Periodic g P → ∀ t : ℝ,
      HasFinitePVariationOn p g (Set.Icc 0 P) →
        HasFinitePVariationOn p (fun x ↦ g (x + t)) (Set.Icc 0 P) := by
    intro g hg t hgf
    rw [hasFinitePVariationOn_iff] at hgf ⊢
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hgf)
      (ePVariationOn_translate_le hp hP hg t)
  refine ⟨fun htrans ↦ ?_, hback hf h⟩
  let g : ℝ → E := fun x ↦ f (x + h)
  have hg : Function.Periodic g P := fun x ↦ by
    dsimp only [g]
    rw [add_right_comm, hf]
  have hfg : (fun x ↦ g (x + -h)) = f := by
    funext x
    simp [g]
  simpa only [hfg] using hback hg (-h) htrans

/-- Sharp periodic translation upper bound for `pVariationSeminorm` on `[0, P]` (`0 < p`, `0 < P`).
-/
theorem pVariationSeminorm_translate_le {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) (h : ℝ) :
    pVariationSeminorm p (fun x ↦ f (x + h)) (Set.Icc 0 P) ≤
      (2 : ℝ) ^ (1 / p) * pVariationSeminorm p f (Set.Icc 0 P) := by
  by_cases hfin : HasFinitePVariationOn p f (Set.Icc 0 P)
  · have htop : 2 * ePVariationOn p f (Set.Icc 0 P) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hasFinitePVariationOn_iff.mp hfin)
    have htoReal : (ePVariationOn p (fun x ↦ f (x + h)) (Set.Icc 0 P)).toReal ≤
        2 * (ePVariationOn p f (Set.Icc 0 P)).toReal := by
      have h1 := ENNReal.toReal_mono htop (ePVariationOn_translate_le hp hP hf h)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h1
    calc pVariationSeminorm p (fun x ↦ f (x + h)) (Set.Icc 0 P)
        ≤ (2 * (ePVariationOn p f (Set.Icc 0 P)).toReal) ^ (1 / p) := by
          rw [pVariationSeminorm_def]
          exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)
      _ = (2 : ℝ) ^ (1 / p) * pVariationSeminorm p f (Set.Icc 0 P) := by
          rw [Real.mul_rpow zero_le_two ENNReal.toReal_nonneg, pVariationSeminorm_def]
  · have htop_f : ePVariationOn p f (Set.Icc 0 P) = ⊤ := by
      simpa [hasFinitePVariationOn_iff] using hfin
    have hnot : ¬ HasFinitePVariationOn p (fun x ↦ f (x + h)) (Set.Icc 0 P) := by
      rwa [hasFinitePVariationOn_translate_iff hp hP hf h]
    have htop_g : ePVariationOn p (fun x ↦ f (x + h)) (Set.Icc 0 P) = ⊤ := by
      simpa [hasFinitePVariationOn_iff] using hnot
    rw [pVariationSeminorm_def, pVariationSeminorm_def, htop_f, htop_g, ENNReal.toReal_top,
      one_div, Real.zero_rpow (inv_ne_zero hp.ne'), mul_zero]

private lemma nat_mul_block_sum_le {p P : ℝ} (hP : 0 < P) {f : ℝ → E}
    (hf : Function.Periodic f P) {m n : ℕ} (hm : 1 ≤ m) {u : ℕ → ℝ}
    (hu_strict : StrictMonoOn u (Set.Iic n)) (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P)
    (k : ℕ) :
    let blk : ℕ → ℕ := fun i ↦ Nat.floor ((m : ℝ) * u i / P)
    let B_k : Finset ℕ :=
      (Finset.range n).filter fun i ↦ blk i = k ∧ (m : ℝ) * u (i + 1) ≤ ((k : ℝ) + 1) * P
    ∑ i ∈ B_k, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p ≤
      ePVariationOn p f (Set.Icc 0 P) := by
  intro blk B_k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let v : ℕ → ℝ := fun j ↦ min (max ((m : ℝ) * u j - (k : ℝ) * P) 0) P
  have hv_mono : MonotoneOn v (Set.Iic n) := fun i hi j hj hij ↦
    min_le_min (max_le_max (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (hu_strict.monotoneOn hi hj hij) hm_pos.le) _) le_rfl) le_rfl
  have hv_mem : ∀ j ≤ n, v j ∈ Set.Icc 0 P := fun j _ ↦
    ⟨le_min (le_max_right _ _) hP.le, min_le_right _ _⟩
  have hterm : ∀ i ∈ B_k,
      edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p =
        edist (f (v (i + 1))) (f (v i)) ^ p := by
    intro i hi
    simp only [B_k, Finset.mem_filter, Finset.mem_range] at hi
    have hle_u : u i ≤ u (i + 1) :=
      (hu_strict (Set.mem_Iic.mpr hi.1.le) (Set.mem_Iic.mpr hi.1) (Nat.lt_succ_self i)).le
    have hk_le : (k : ℝ) * P ≤ (m : ℝ) * u i := by
      have hfl : (k : ℝ) ≤ (m : ℝ) * u i / P := by
        rw [← hi.2.1]
        exact Nat.floor_le
          (div_nonneg (mul_nonneg hm_pos.le (hu_mem i (Set.mem_Iic.mpr hi.1.le)).1) hP.le)
      exact (le_div_iff₀ hP).mp hfl
    have hle1 : (m : ℝ) * u i ≤ (m : ℝ) * u (i + 1) :=
      mul_le_mul_of_nonneg_left hle_u hm_pos.le
    have hle2 : (m : ℝ) * u (i + 1) ≤ (k : ℝ) * P + P := by linarith [hi.2.2]
    have hvi : v i = (m : ℝ) * u i - (k : ℝ) * P := by
      dsimp only [v]
      rw [max_eq_left (sub_nonneg.mpr hk_le), min_eq_left (by linarith)]
    have hvi1 : v (i + 1) = (m : ℝ) * u (i + 1) - (k : ℝ) * P := by
      dsimp only [v]
      rw [max_eq_left (sub_nonneg.mpr (hk_le.trans hle1)), min_eq_left (by linarith)]
    have hfi : f ((m : ℝ) * u i) = f (v i) := by
      have harg : v i + (k : ℝ) * P = (m : ℝ) * u i := by rw [hvi]; ring
      conv_lhs => rw [← harg, hf.nat_mul k]
    have hfi1 : f ((m : ℝ) * u (i + 1)) = f (v (i + 1)) := by
      have harg : v (i + 1) + (k : ℝ) * P = (m : ℝ) * u (i + 1) := by rw [hvi1]; ring
      conv_lhs => rw [← harg, hf.nat_mul k]
    rw [hfi, hfi1]
  calc ∑ i ∈ B_k, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p
      = ∑ i ∈ B_k, edist (f (v (i + 1))) (f (v i)) ^ p := Finset.sum_congr rfl hterm
    _ ≤ ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ePVariationOn p f (Set.Icc 0 P) :=
        ePVariationOn.sum_le_of_monotoneOn_Iic hv_mono fun i hi ↦ hv_mem i hi

/-- Sharp periodic integer-dilation upper bound for `ePVariationOn`: for a `P`-periodic map
(`0 < P`) and `1 ≤ m`, `ePVariationOn p (fun x ↦ f (m * x)) (Set.Icc 0 P)` (`0 < p`) is bounded
by `(2 * m - 1) * ePVariationOn p f (Set.Icc 0 P)`. -/
theorem ePVariationOn_nat_mul_le {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) {m : ℕ} (hm : 1 ≤ m) :
    ePVariationOn p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P) ≤
      ((2 * m - 1 : ℕ) : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [ePVariationOn_eq_strictMonoOn hp (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P)]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  let blk : ℕ → ℕ := fun i ↦ Nat.floor ((m : ℝ) * u i / P)
  let B : ℕ → Finset ℕ := fun k ↦
    (Finset.range n).filter fun i ↦ blk i = k ∧ (m : ℝ) * u (i + 1) ≤ ((k : ℝ) + 1) * P
  let C : Finset ℕ :=
    (Finset.range n).filter fun i ↦ ((blk i : ℝ) + 1) * P < (m : ℝ) * u (i + 1)
  have hblk_lt : ∀ i ∈ Finset.range n, blk i < m := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt_u : u i < u (i + 1) :=
      hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
    have hlt_P : u i < P := hlt_u.trans_le (hu_mem (i + 1) (Set.mem_Iic.mpr hi)).2
    have hnonneg : 0 ≤ (m : ℝ) * u i / P :=
      div_nonneg (mul_nonneg hm_pos.le (hu_mem i (Set.mem_Iic.mpr hi.le)).1) hP.le
    have hdiv_lt : (m : ℝ) * u i / P < (m : ℝ) := by
      rw [div_lt_iff₀ hP]
      exact mul_lt_mul_of_pos_left hlt_P hm_pos
    exact Nat.floor_lt hnonneg |>.mpr hdiv_lt
  have hB_bound : ∀ k : ℕ,
      ∑ i ∈ B k, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p ≤
        ePVariationOn p f (Set.Icc 0 P) := fun k ↦
    nat_mul_block_sum_le hP hf hm hu_strict hu_mem k
  have hC_maps : ∀ i ∈ C, blk i ∈ Finset.range (m - 1) := by
    intro i hi
    simp only [C, Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    have hlt_P : (m : ℝ) * u (i + 1) ≤ (m : ℝ) * P :=
      mul_le_mul_of_nonneg_left (hu_mem (i + 1) (Set.mem_Iic.mpr hi.1)).2 hm_pos.le
    have hlt_m : ((blk i : ℝ) + 1) * P < (m : ℝ) * P := hi.2.trans_le hlt_P
    have hlt_real : (blk i : ℝ) + 1 < (m : ℝ) := lt_of_mul_lt_mul_right hlt_m hP.le
    have hlt_nat : blk i + 1 < m := by exact_mod_cast hlt_real
    omega
  have hC_inj : Set.InjOn blk (C : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle_u : u (i + 1) ≤ u j :=
        hu_strict.monotoneOn (Set.mem_Iic.mpr hi.1) (Set.mem_Iic.mpr hj.1.le) hlt
      have hlt_div : ((blk i + 1 : ℕ) : ℝ) < (m : ℝ) * u j / P := by
        rw [lt_div_iff₀ hP, Nat.cast_add, Nat.cast_one]
        exact hi.2.trans_le (mul_le_mul_of_nonneg_left hle_u hm_pos.le)
      have hle_blk : blk i + 1 ≤ blk j := Nat.le_floor hlt_div.le
      omega
    · have hle_u : u (j + 1) ≤ u i :=
        hu_strict.monotoneOn (Set.mem_Iic.mpr hj.1) (Set.mem_Iic.mpr hi.1.le) hlt
      have hlt_div : ((blk j + 1 : ℕ) : ℝ) < (m : ℝ) * u i / P := by
        rw [lt_div_iff₀ hP, Nat.cast_add, Nat.cast_one]
        exact hj.2.trans_le (mul_le_mul_of_nonneg_left hle_u hm_pos.le)
      have hle_blk : blk j + 1 ≤ blk i := Nat.le_floor hlt_div.le
      omega
  have hC_card : C.card ≤ m - 1 := by
    calc C.card
        ≤ (Finset.range (m - 1)).card := Finset.card_le_card_of_injOn blk hC_maps hC_inj
      _ = m - 1 := Finset.card_range (m - 1)
  have hB_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [B, Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.1.symm.trans hi₂.2.1)
  have hBC_disj : Disjoint ((Finset.range m).biUnion B) C := by
    rw [Finset.disjoint_left]
    intro i hiB hiC
    rw [Finset.mem_biUnion] at hiB
    obtain ⟨k, _, hik⟩ := hiB
    simp only [B, C, Finset.mem_filter] at hik hiC
    rw [hik.2.1] at hiC
    linarith [hik.2.2, hiC.2]
  have hpart : Finset.range n = (Finset.range m).biUnion B ∪ C := by
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, B, C, Finset.mem_filter]
    constructor
    · intro hi
      rcases le_or_gt ((m : ℝ) * u (i + 1)) (((blk i : ℝ) + 1) * P) with hle | hgt
      · exact Or.inl ⟨blk i, hblk_lt i (Finset.mem_range.mpr hi), hi, rfl, hle⟩
      · exact Or.inr ⟨hi, hgt⟩
    · rintro (⟨_, _, hi, _, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hm_sum_eq : m + (m - 1) = 2 * m - 1 := by omega
  calc ∑ i ∈ Finset.range n, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p
      = (∑ i ∈ (Finset.range m).biUnion B,
            edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p) +
          ∑ i ∈ C, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p := by
        rw [hpart, Finset.sum_union hBC_disj]
    _ = (∑ k ∈ Finset.range m,
            ∑ i ∈ B k, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p) +
          ∑ i ∈ C, edist (f ((m : ℝ) * u (i + 1))) (f ((m : ℝ) * u i)) ^ p := by
        rw [Finset.sum_biUnion hB_disj]
    _ ≤ (∑ _k ∈ Finset.range m, ePVariationOn p f (Set.Icc 0 P)) +
          ∑ _i ∈ C, ePVariationOn p f (Set.Icc 0 P) := by
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ hB_bound k)
          (Finset.sum_le_sum fun i _ ↦ periodic_edist_rpow_le_ePVariationOn hP hf _ _)
    _ = (m : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) +
          (C.card : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) +
          ((m - 1 : ℕ) : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by
        gcongr
    _ = ((2 * m - 1 : ℕ) : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) := by
        rw [← add_mul, ← Nat.cast_add, hm_sum_eq]

/-- Periodic integer-dilation invariance of `HasFinitePVariationOn` on `[0, P]` for all `m : ℕ`
(`0 < p`, `0 < P`). -/
theorem hasFinitePVariationOn_nat_mul {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) (m : ℕ)
    (hfv : HasFinitePVariationOn p f (Set.Icc 0 P)) :
    HasFinitePVariationOn p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hasFinitePVariationOn_const hp (f 0) (Set.Icc 0 P)
  · rw [hasFinitePVariationOn_iff] at hfv ⊢
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfv)
      (ePVariationOn_nat_mul_le hp hP hf hm)

/-- Sharp periodic integer-dilation upper bound for `pVariationSeminorm` on `[0, P]`
(`0 < p`, `0 < P`, `1 ≤ m`). -/
theorem pVariationSeminorm_nat_mul_le {p P : ℝ} (hp : 0 < p) (hP : 0 < P)
    {f : ℝ → E} (hf : Function.Periodic f P) {m : ℕ} (hm : 1 ≤ m) :
    pVariationSeminorm p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P) ≤
      ((2 * m - 1 : ℕ) : ℝ) ^ (1 / p) * pVariationSeminorm p f (Set.Icc 0 P) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_cases hfin : HasFinitePVariationOn p f (Set.Icc 0 P)
  · have htop : ((2 * m - 1 : ℕ) : ℝ≥0∞) * ePVariationOn p f (Set.Icc 0 P) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hasFinitePVariationOn_iff.mp hfin)
    have htoReal : (ePVariationOn p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P)).toReal ≤
        ((2 * m - 1 : ℕ) : ℝ) * (ePVariationOn p f (Set.Icc 0 P)).toReal := by
      have h1 := ENNReal.toReal_mono htop (ePVariationOn_nat_mul_le hp hP hf hm)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h1
    calc pVariationSeminorm p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P)
        ≤ (((2 * m - 1 : ℕ) : ℝ) * (ePVariationOn p f (Set.Icc 0 P)).toReal) ^ (1 / p) := by
          rw [pVariationSeminorm_def]
          exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)
      _ = ((2 * m - 1 : ℕ) : ℝ) ^ (1 / p) * pVariationSeminorm p f (Set.Icc 0 P) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) ENNReal.toReal_nonneg, pVariationSeminorm_def]
  · have hlower : ePVariationOn p f (Set.Icc 0 P) ≤
        ePVariationOn p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P) := by
      have hid : f = (fun x ↦ f ((m : ℝ) * x)) ∘ (fun x ↦ x / (m : ℝ)) := by
        funext x
        simp [mul_div_cancel₀ _ hm_pos.ne']
      conv_lhs => rw [hid]
      refine ePVariationOn.comp_le_of_monotoneOn (fun x ↦ f ((m : ℝ) * x))
        (fun x ↦ x / (m : ℝ)) (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right hxy hm_pos.le) ?_
      intro x hx
      refine ⟨div_nonneg hx.1 hm_pos.le, ?_⟩
      exact (div_le_div_of_nonneg_right hx.2 hm_pos.le).trans (div_le_self hP.le hm_ge1)
    have htop_f : ePVariationOn p f (Set.Icc 0 P) = ⊤ := by
      simpa [hasFinitePVariationOn_iff] using hfin
    have htop_m : ePVariationOn p (fun x ↦ f ((m : ℝ) * x)) (Set.Icc 0 P) = ⊤ :=
      top_unique (htop_f ▸ hlower)
    rw [pVariationSeminorm_def, pVariationSeminorm_def, htop_f, htop_m, ENNReal.toReal_top,
      one_div, Real.zero_rpow (inv_ne_zero hp.ne'), mul_zero]

end PeriodicVariation

/-! ### Shifted difference identity and dyadic expansion for `riemannRConj` -/

section DyadicExpansion

private lemma sin_pi_sq_div_two_of_even (j : ℕ) :
    Real.sin (Real.pi * ((2 * j : ℝ) ^ 2) / 2) = 0 := by
  have harg : Real.pi * ((2 * j : ℝ) ^ 2) / 2 = (((2 * j ^ 2 : ℕ) : ℝ) * Real.pi) := by
    push_cast; ring
  rw [harg, Real.sin_nat_mul_pi]

private lemma sin_pi_sq_div_two_of_odd (k : ℕ) :
    Real.sin (Real.pi * ((2 * k + 1 : ℝ) ^ 2) / 2) = 1 := by
  have harg : Real.pi * ((2 * k + 1 : ℝ) ^ 2) / 2 =
      Real.pi / 2 + (((k * (k + 1) : ℕ) : ℝ) * (2 * Real.pi)) := by
    push_cast; ring
  rw [harg, Real.sin_periodic.nat_mul (k * (k + 1)) (Real.pi / 2), Real.sin_pi_div_two]

private def parityEquivNat : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv
    | Sum.inl k => by dsimp only; simp
    | Sum.inr k => by
      dsimp only
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 1
      omega
  right_inv n := by
    dsimp only
    by_cases h : n % 2 = 0 <;> simp [h] <;> omega

/-- Shifted difference identity for `riemannR` over odd frequencies. -/
theorem riemannR_add_half_sub_sub_half (x : ℝ) :
    riemannR (x + 1 / 2) - riemannR (x - 1 / 2) =
      2 * ∑' k : ℕ, Real.cos (Real.pi * ((2 * k + 1 : ℝ) ^ 2) * x) / ((2 * k + 1 : ℝ) ^ 2) := by
  have hs1 := summable_riemannR_term (x + 1 / 2)
  have hs2 := summable_riemannR_term (x - 1 / 2)
  have hs_diff := hs1.sub hs2
  let F : ℕ → ℝ := fun n ↦
    Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * (x + 1 / 2)) / ((n + 1 : ℝ) ^ 2) -
      Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * (x - 1 / 2)) / ((n + 1 : ℝ) ^ 2)
  have hdiff_eq : riemannR (x + 1 / 2) - riemannR (x - 1 / 2) = ∑' n : ℕ, F n := by
    rw [riemannR_def, riemannR_def, ← hs1.tsum_sub hs2]
  have hs_sum : Summable (F ∘ parityEquivNat) := parityEquivNat.summable_iff.mpr hs_diff
  have hF_inl : ∀ k : ℕ,
      F (parityEquivNat (Sum.inl k)) =
        2 * (Real.cos (Real.pi * ((2 * k + 1 : ℝ) ^ 2) * x) / ((2 * k + 1 : ℝ) ^ 2)) := by
    intro k
    dsimp only [F, parityEquivNat, Equiv.coe_fn_mk]
    have h1 : Real.pi * ((2 * k + 1 : ℝ) ^ 2) * (x + 1 / 2) =
        Real.pi * ((2 * k + 1 : ℝ) ^ 2) * x + Real.pi * ((2 * k + 1 : ℝ) ^ 2) / 2 := by ring
    have h2 : Real.pi * ((2 * k + 1 : ℝ) ^ 2) * (x - 1 / 2) =
        Real.pi * ((2 * k + 1 : ℝ) ^ 2) * x - Real.pi * ((2 * k + 1 : ℝ) ^ 2) / 2 := by ring
    push_cast
    rw [h1, h2, ← sub_div, Real.sin_add, Real.sin_sub, sin_pi_sq_div_two_of_odd k]
    ring
  have hF_inr : ∀ k : ℕ, F (parityEquivNat (Sum.inr k)) = 0 := by
    intro k
    dsimp only [F, parityEquivNat, Equiv.coe_fn_mk]
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = (2 * ((k : ℝ) + 1)) := by push_cast; ring
    have h1 : Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) * (x + 1 / 2) =
        Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) * x +
          Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) / 2 := by ring
    have h2 : Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) * (x - 1 / 2) =
        Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) * x -
          Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) / 2 := by ring
    rw [hcast, h1, h2, ← sub_div, Real.sin_add, Real.sin_sub]
    have hsin0 : Real.sin (Real.pi * ((2 * ((k : ℝ) + 1)) ^ 2) / 2) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using sin_pi_sq_div_two_of_even (k + 1)
    rw [hsin0]
    ring
  rw [hdiff_eq, ← parityEquivNat.tsum_eq F]
  change ∑' s : ℕ ⊕ ℕ, (F ∘ parityEquivNat) s = _
  rw [(hs_sum.comp_injective Sum.inl_injective).tsum_sum
    (hs_sum.comp_injective Sum.inr_injective)]
  simp only [Function.comp_apply, hF_inl, hF_inr, tsum_zero, add_zero, tsum_mul_left]

private def splitTwoPos (m : ℕ) : ℕ × ℕ :=
  if hm : m = 0 then (0, 0)
  else if m % 2 = 1 then (0, m / 2)
  else
    let p := splitTwoPos (m / 2)
    (p.1 + 1, p.2)
termination_by m
decreasing_by
  omega

private lemma splitTwoPos_spec {m : ℕ} (hm : 0 < m) :
    2 ^ (splitTwoPos m).1 * (2 * (splitTwoPos m).2 + 1) = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [splitTwoPos]
    split_ifs with hm0 hmod
    · exact absurd hm0 hm.ne'
    · dsimp only
      rw [pow_zero, one_mul]
      omega
    · have hhalf_pos : 0 < m / 2 := by omega
      have hhalf_lt : m / 2 < m := Nat.div_lt_self hm one_lt_two
      have hrec := ih (m / 2) hhalf_lt hhalf_pos
      dsimp only
      calc 2 ^ ((splitTwoPos (m / 2)).1 + 1) * (2 * (splitTwoPos (m / 2)).2 + 1)
          = 2 * (2 ^ (splitTwoPos (m / 2)).1 * (2 * (splitTwoPos (m / 2)).2 + 1)) := by ring
        _ = 2 * (m / 2) := by rw [hrec]
        _ = m := by omega

private lemma splitTwoPos_pow_mul_odd (l k : ℕ) :
    splitTwoPos (2 ^ l * (2 * k + 1)) = (l, k) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul, splitTwoPos]
    have hne : 2 * k + 1 ≠ 0 := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
    ext
    · rfl
    · dsimp only; omega
  | succ l ih =>
    have hval : 2 ^ (l + 1) * (2 * k + 1) = 2 * (2 ^ l * (2 * k + 1)) := by ring
    rw [hval, splitTwoPos]
    have hpow_pos : 0 < 2 ^ l * (2 * k + 1) := mul_pos (pow_pos two_pos l) (by omega)
    have hne : 2 * (2 ^ l * (2 * k + 1)) ≠ 0 := by omega
    have hmod : ¬ (2 * (2 ^ l * (2 * k + 1))) % 2 = 1 := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
    have hdiv : 2 * (2 ^ l * (2 * k + 1)) / 2 = 2 ^ l * (2 * k + 1) := by omega
    rw [hdiv, ih]

private def dyadicEquivNat : ℕ × ℕ ≃ ℕ where
  toFun p := 2 ^ p.1 * (2 * p.2 + 1) - 1
  invFun n := splitTwoPos (n + 1)
  left_inv p := by
    rcases p with ⟨l, k⟩
    have hpos : 0 < 2 ^ l * (2 * k + 1) := mul_pos (pow_pos two_pos l) (by omega)
    have hadd : 2 ^ l * (2 * k + 1) - 1 + 1 = 2 ^ l * (2 * k + 1) := by omega
    dsimp only
    rw [hadd, splitTwoPos_pow_mul_odd]
  right_inv n := by
    dsimp only
    rw [splitTwoPos_spec (Nat.succ_pos n)]
    omega

/-- Dyadic expansion of the conjugate Fourier series `riemannRConj`. -/
theorem riemannRConj_eq_neg_tsum_dyadic (x : ℝ) :
    riemannRConj x =
      -∑' l : ℕ, (2 : ℝ)⁻¹ ^ (2 * l + 1) *
        (riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)) := by
  let f : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)
  have hf : Summable f := summable_riemannRConj_term x
  have hf_prod : Summable (f ∘ dyadicEquivNat) := dyadicEquivNat.summable_iff.mpr hf
  have htsum_eq :
      ∑' n : ℕ, f n = ∑' l : ℕ, ∑' k : ℕ, f (dyadicEquivNat (l, k)) := by
    rw [← dyadicEquivNat.tsum_eq f]
    exact hf_prod.tsum_prod
  have hrow : ∀ l : ℕ,
      (∑' k : ℕ, f (dyadicEquivNat (l, k))) =
        (2 : ℝ)⁻¹ ^ (2 * l + 1) *
          (riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)) := by
    intro l
    rw [riemannR_add_half_sub_sub_half (2 ^ (2 * l) * x)]
    have hpow : (2 : ℝ)⁻¹ ^ (2 * l + 1) * 2 = (2 : ℝ)⁻¹ ^ (2 * l) := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    rw [← mul_assoc, hpow, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, dyadicEquivNat, Equiv.coe_fn_mk]
    have hpos : 0 < 2 ^ l * (2 * k + 1) := mul_pos (pow_pos two_pos l) (by omega)
    have hcast : ((2 ^ l * (2 * k + 1) - 1 : ℕ) : ℝ) + 1 =
        (2 : ℝ) ^ l * (2 * (k : ℝ) + 1) := by
      have hnat : 2 ^ l * (2 * k + 1) - 1 + 1 = 2 ^ l * (2 * k + 1) := by omega
      calc ((2 ^ l * (2 * k + 1) - 1 : ℕ) : ℝ) + 1
          = ((2 ^ l * (2 * k + 1) - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ = ((2 ^ l * (2 * k + 1) : ℕ) : ℝ) := by rw [hnat]
        _ = (2 : ℝ) ^ l * (2 * (k : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have harg : Real.pi * (((2 : ℝ) ^ l * (2 * (k : ℝ) + 1)) ^ 2) * x =
        Real.pi * ((2 * (k : ℝ) + 1) ^ 2) * (2 ^ (2 * l) * x) := by
      rw [mul_pow, ← pow_mul, mul_comm l 2]
      ring
    have hden : ((2 : ℝ) ^ l * (2 * (k : ℝ) + 1)) ^ 2 =
        ((2 : ℝ) ^ (2 * l)) * ((2 * (k : ℝ) + 1) ^ 2) := by
      rw [mul_pow, ← pow_mul, mul_comm l 2]
    rw [harg, hden]
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [riemannRConj_def]
  change -(∑' n : ℕ, f n) = _
  rw [htsum_eq]
  congr 1
  exact tsum_congr hrow

end DyadicExpansion

/-! ### Conjugate-series variation and Theorem 1.1 -/

section ConjugateVariation

private noncomputable def dyadicDiff (l : ℕ) (x : ℝ) : ℝ :=
  riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)

private lemma hasFinitePVariationOn_dyadicDiff {p : ℝ} (hp : 1 ≤ p)
    (hR : HasFinitePVariationOn p riemannR (Set.Icc 0 2)) (l : ℕ) :
    HasFinitePVariationOn p (dyadicDiff l) (Set.Icc 0 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hadd_per : Function.Periodic (fun y ↦ riemannR (y + 1 / 2)) 2 := fun y ↦ by
    dsimp only
    rw [add_right_comm, periodic_riemannR]
  have hsub_per : Function.Periodic (fun y ↦ riemannR (y - 1 / 2)) 2 := fun y ↦ by
    dsimp only
    rw [sub_eq_add_neg, add_right_comm, periodic_riemannR, ← sub_eq_add_neg]
  have hadd_fin : HasFinitePVariationOn p (fun y ↦ riemannR (y + 1 / 2)) (Set.Icc 0 2) :=
    (hasFinitePVariationOn_translate_iff hp0 two_pos periodic_riemannR (1 / 2)).mpr hR
  have hsub_fin : HasFinitePVariationOn p (fun y ↦ riemannR (y - 1 / 2)) (Set.Icc 0 2) := by
    have h := (hasFinitePVariationOn_translate_iff hp0 two_pos periodic_riemannR (-(1 / 2))).mpr hR
    simpa only [← sub_eq_add_neg] using h
  have h1 : HasFinitePVariationOn p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hasFinitePVariationOn_nat_mul hp0 two_pos hadd_per (2 ^ (2 * l)) hadd_fin
  have h2 : HasFinitePVariationOn p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hasFinitePVariationOn_nat_mul hp0 two_pos hsub_per (2 ^ (2 * l)) hsub_fin
  exact h1.sub h2 hp

private lemma pVariationSeminorm_dyadicDiff_le {p : ℝ} (hp : 1 ≤ p)
    (hR : HasFinitePVariationOn p riemannR (Set.Icc 0 2)) (l : ℕ) :
    pVariationSeminorm p (dyadicDiff l) (Set.Icc 0 2) ≤
      2 * (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
        pVariationSeminorm p riemannR (Set.Icc 0 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hadd_per : Function.Periodic (fun y ↦ riemannR (y + 1 / 2)) 2 := fun y ↦ by
    dsimp only
    rw [add_right_comm, periodic_riemannR]
  have hsub_per : Function.Periodic (fun y ↦ riemannR (y - 1 / 2)) 2 := fun y ↦ by
    dsimp only
    rw [sub_eq_add_neg, add_right_comm, periodic_riemannR, ← sub_eq_add_neg]
  have hadd_fin : HasFinitePVariationOn p (fun y ↦ riemannR (y + 1 / 2)) (Set.Icc 0 2) :=
    (hasFinitePVariationOn_translate_iff hp0 two_pos periodic_riemannR (1 / 2)).mpr hR
  have hsub_fin : HasFinitePVariationOn p (fun y ↦ riemannR (y - 1 / 2)) (Set.Icc 0 2) := by
    have h := (hasFinitePVariationOn_translate_iff hp0 two_pos periodic_riemannR (-(1 / 2))).mpr hR
    simpa only [← sub_eq_add_neg] using h
  have h1_fin :
      HasFinitePVariationOn p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hasFinitePVariationOn_nat_mul hp0 two_pos hadd_per (2 ^ (2 * l)) hadd_fin
  have h2_fin :
      HasFinitePVariationOn p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hasFinitePVariationOn_nat_mul hp0 two_pos hsub_per (2 ^ (2 * l)) hsub_fin
  have hm : 1 ≤ 2 ^ (2 * l) := Nat.one_le_pow _ _ (by omega)
  have hmul_le : (((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ)) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l := by
    have hnat : ((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * l) := by
      have hle : 2 * 2 ^ (2 * l) - 1 ≤ 2 * 2 ^ (2 * l) := Nat.sub_le _ _
      exact_mod_cast hle
    have hrpow : (((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ)) ^ (1 / p) ≤
        (2 * (2 : ℝ) ^ (2 * l)) ^ (1 / p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnat (one_div_nonneg.mpr hp0.le)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_natCast (2 : ℝ) (2 * l), ← Real.rpow_mul zero_le_two]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / p)) l, ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hfour : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / p) = (4 : ℝ) ^ (1 / p) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]
    norm_num
  have hV_nonneg : 0 ≤ pVariationSeminorm p riemannR (Set.Icc 0 2) :=
    pVariationSeminorm_nonneg p riemannR (Set.Icc 0 2)
  have hb1 : pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2) ≤
      (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
        pVariationSeminorm p riemannR (Set.Icc 0 2) := by
    have hd := pVariationSeminorm_nat_mul_le hp0 two_pos hadd_per hm
    have ht := pVariationSeminorm_translate_le hp0 two_pos periodic_riemannR (1 / 2)
    have hd' : pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2) ≤
        ((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ) ^ (1 / p) *
          pVariationSeminorm p (fun y ↦ riemannR (y + 1 / 2)) (Set.Icc 0 2) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
    calc pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2)
        ≤ ((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ) ^ (1 / p) *
            ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2)) :=
          hd'.trans (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ ((2 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l) *
            ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2)) :=
          mul_le_mul_of_nonneg_right hmul_le (mul_nonneg (Real.rpow_nonneg zero_le_two _) hV_nonneg)
      _ = (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
            pVariationSeminorm p riemannR (Set.Icc 0 2) := by
          calc ((2 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l) *
                  ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2))
              = ((2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / p)) * ((2 : ℝ) ^ (2 / p)) ^ l *
                  pVariationSeminorm p riemannR (Set.Icc 0 2) := by ring
            _ = (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
                  pVariationSeminorm p riemannR (Set.Icc 0 2) := by rw [hfour]
  have hb2 : pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2) ≤
      (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
        pVariationSeminorm p riemannR (Set.Icc 0 2) := by
    have hd := pVariationSeminorm_nat_mul_le hp0 two_pos hsub_per hm
    have ht := pVariationSeminorm_translate_le hp0 two_pos periodic_riemannR (-(1 / 2))
    have ht' : pVariationSeminorm p (fun y ↦ riemannR (y - 1 / 2)) (Set.Icc 0 2) ≤
        (2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2) := by
      simpa only [← sub_eq_add_neg] using ht
    have hd' : pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2) ≤
        ((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ) ^ (1 / p) *
          pVariationSeminorm p (fun y ↦ riemannR (y - 1 / 2)) (Set.Icc 0 2) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
    calc pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2)
        ≤ ((2 * 2 ^ (2 * l) - 1 : ℕ) : ℝ) ^ (1 / p) *
            ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2)) :=
          hd'.trans (mul_le_mul_of_nonneg_left ht' (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ ((2 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l) *
            ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2)) :=
          mul_le_mul_of_nonneg_right hmul_le (mul_nonneg (Real.rpow_nonneg zero_le_two _) hV_nonneg)
      _ = (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
            pVariationSeminorm p riemannR (Set.Icc 0 2) := by
          calc ((2 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l) *
                  ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p riemannR (Set.Icc 0 2))
              = ((2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / p)) * ((2 : ℝ) ^ (2 / p)) ^ l *
                  pVariationSeminorm p riemannR (Set.Icc 0 2) := by ring
            _ = (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
                  pVariationSeminorm p riemannR (Set.Icc 0 2) := by rw [hfour]
  calc pVariationSeminorm p (dyadicDiff l) (Set.Icc 0 2)
      ≤ pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x + 1 / 2)) (Set.Icc 0 2) +
          pVariationSeminorm p (fun x ↦ riemannR (2 ^ (2 * l) * x - 1 / 2)) (Set.Icc 0 2) :=
        pVariationSeminorm_sub_le hp h1_fin h2_fin
    _ ≤ (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
            pVariationSeminorm p riemannR (Set.Icc 0 2) +
          (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
            pVariationSeminorm p riemannR (Set.Icc 0 2) := add_le_add hb1 hb2
    _ = 2 * (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l *
          pVariationSeminorm p riemannR (Set.Icc 0 2) := by ring

/-- For `1 < p`, if `riemannR` has finite $p$-variation on `[0, 2]`, then so does its conjugate
series `riemannRConj`. -/
theorem hasFinitePVariationOn_riemannRConj_of_riemannR {p : ℝ} (hp : 1 < p)
    (hR : HasFinitePVariationOn p riemannR (Set.Icc 0 2)) :
    HasFinitePVariationOn p riemannRConj (Set.Icc 0 2) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  let term : ℕ → ℝ → ℝ := fun l x ↦ (2 : ℝ)⁻¹ ^ (2 * l + 1) * dyadicDiff l x
  let partialSum : ℕ → ℝ → ℝ := fun N x ↦ -∑ l ∈ Finset.range N, term l x
  let r : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ (2 / p)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    have hexp : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
    have hpow : (2 : ℝ) ^ (2 / p) < (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4] at hpow
    dsimp only [r]
    linarith
  let V : ℝ := pVariationSeminorm p riemannR (Set.Icc 0 2)
  let C : ℝ := (4 : ℝ) ^ (1 / p) * V / (1 - r)
  have hC0 : 0 ≤ C := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pVariationSeminorm_nonneg p riemannR _))
    (sub_nonneg.mpr hr_lt1.le)
  have hterm_fin : ∀ l : ℕ, HasFinitePVariationOn p (term l) (Set.Icc 0 2) := fun l ↦
    (hasFinitePVariationOn_dyadicDiff hp1 hR l).const_smul hp0.le ((2 : ℝ)⁻¹ ^ (2 * l + 1))
  have hterm_norm : ∀ l : ℕ,
      pVariationSeminorm p (term l) (Set.Icc 0 2) ≤ (4 : ℝ) ^ (1 / p) * V * r ^ l := by
    intro l
    have hcoeff : 0 ≤ (2 : ℝ)⁻¹ ^ (2 * l + 1) := by positivity
    have hsmul : pVariationSeminorm p (term l) (Set.Icc 0 2) =
        (2 : ℝ)⁻¹ ^ (2 * l + 1) * pVariationSeminorm p (dyadicDiff l) (Set.Icc 0 2) := by
      change pVariationSeminorm p (((2 : ℝ)⁻¹ ^ (2 * l + 1)) • dyadicDiff l) (Set.Icc 0 2) = _
      rw [pVariationSeminorm_const_smul hp0, Real.norm_of_nonneg hcoeff]
    rw [hsmul]
    calc (2 : ℝ)⁻¹ ^ (2 * l + 1) * pVariationSeminorm p (dyadicDiff l) (Set.Icc 0 2)
        ≤ (2 : ℝ)⁻¹ ^ (2 * l + 1) * (2 * (4 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (2 / p)) ^ l * V) :=
          mul_le_mul_of_nonneg_left (pVariationSeminorm_dyadicDiff_le hp1 hR l) hcoeff
      _ = (4 : ℝ) ^ (1 / p) * V * r ^ l := by
          dsimp only [r]
          rw [pow_succ', pow_mul, mul_pow]
          norm_num
          ring
  have hsum_fin_pos : ∀ N : ℕ,
      HasFinitePVariationOn p (fun x ↦ ∑ l ∈ Finset.range N, term l x) (Set.Icc 0 2) ∧
        pVariationSeminorm p (fun x ↦ ∑ l ∈ Finset.range N, term l x) (Set.Icc 0 2) ≤
          ∑ l ∈ Finset.range N, pVariationSeminorm p (term l) (Set.Icc 0 2) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨hasFinitePVariationOn_const hp0 0 (Set.Icc 0 2),
        (pVariationSeminorm_const hp0 0 (Set.Icc 0 2)).le⟩
    | succ N ih =>
      have heq : (fun x ↦ ∑ l ∈ Finset.range (N + 1), term l x) =
          (fun x ↦ ∑ l ∈ Finset.range N, term l x) + term N := by
        funext x
        rw [Finset.sum_range_succ, Pi.add_apply]
      rw [heq]
      refine ⟨ih.1.add (hterm_fin N) hp1, ?_⟩
      calc pVariationSeminorm p ((fun x ↦ ∑ l ∈ Finset.range N, term l x) + term N) (Set.Icc 0 2)
          ≤ pVariationSeminorm p (fun x ↦ ∑ l ∈ Finset.range N, term l x) (Set.Icc 0 2) +
              pVariationSeminorm p (term N) (Set.Icc 0 2) :=
            pVariationSeminorm_add_le hp1 ih.1 (hterm_fin N)
        _ ≤ (∑ l ∈ Finset.range N, pVariationSeminorm p (term l) (Set.Icc 0 2)) +
              pVariationSeminorm p (term N) (Set.Icc 0 2) :=
            add_le_add ih.2 le_rfl
        _ = ∑ l ∈ Finset.range (N + 1), pVariationSeminorm p (term l) (Set.Icc 0 2) :=
            (Finset.sum_range_succ _ N).symm
  have hgeom_sum : Summable fun l : ℕ ↦ (4 : ℝ) ^ (1 / p) * V * r ^ l :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ((4 : ℝ) ^ (1 / p) * V)
  have hgeom_tsum : ∑' l : ℕ, (4 : ℝ) ^ (1 / p) * V * r ^ l = C := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    dsimp only [C]
    ring
  have hpart_bound : ∀ N : ℕ,
      ePVariationOn p (partialSum N) (Set.Icc 0 2) ≤ ENNReal.ofReal (C ^ p) := by
    intro N
    obtain ⟨hfin_pos, hle_pos⟩ := hsum_fin_pos N
    have hfin_N : HasFinitePVariationOn p (partialSum N) (Set.Icc 0 2) := hfin_pos.neg
    have hle_N : pVariationSeminorm p (partialSum N) (Set.Icc 0 2) ≤ C := by
      calc pVariationSeminorm p (partialSum N) (Set.Icc 0 2)
          = pVariationSeminorm p (fun x ↦ ∑ l ∈ Finset.range N, term l x) (Set.Icc 0 2) :=
            pVariationSeminorm_neg p _ (Set.Icc 0 2)
        _ ≤ ∑ l ∈ Finset.range N, pVariationSeminorm p (term l) (Set.Icc 0 2) := hle_pos
        _ ≤ ∑ l ∈ Finset.range N, (4 : ℝ) ^ (1 / p) * V * r ^ l :=
            Finset.sum_le_sum fun l _ ↦ hterm_norm l
        _ ≤ ∑' l : ℕ, (4 : ℝ) ^ (1 / p) * V * r ^ l :=
            hgeom_sum.sum_le_tsum (Finset.range N) fun l _ ↦ by
              exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (pVariationSeminorm_nonneg p _ _)) (pow_nonneg hr_pos.le l)
        _ = C := hgeom_tsum
    rw [← ofReal_pVariationSeminorm_rpow hp0 hfin_N]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (pVariationSeminorm_nonneg p _ _) hle_N hp0.le)
  have htend : ∀ x ∈ Set.Icc (0 : ℝ) 2,
      Tendsto (fun N ↦ partialSum N x) atTop (𝓝 (riemannRConj x)) := by
    intro x _
    have hgeom_x : Summable fun l : ℕ ↦ (4 : ℝ) * (4⁻¹ : ℝ) ^ l :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4
    have hsum_term : Summable fun l : ℕ ↦ term l x := by
      refine hgeom_x.of_norm_bounded fun l ↦ ?_
      dsimp only [term, dyadicDiff]
      have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * l + 1) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nonneg]
      have hdiff_abs :
          |riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)| ≤ 4 :=
        calc |riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)|
            ≤ |riemannR (2 ^ (2 * l) * x + 1 / 2)| + |riemannR (2 ^ (2 * l) * x - 1 / 2)| :=
              abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (abs_riemannR_le _) (abs_riemannR_le _)
          _ = 4 := by norm_num
      have hpow_le : (2 : ℝ)⁻¹ ^ (2 * l + 1) ≤ (4⁻¹ : ℝ) ^ l := by
        rw [pow_succ', pow_mul]
        norm_num
      calc (2 : ℝ)⁻¹ ^ (2 * l + 1) *
              |riemannR (2 ^ (2 * l) * x + 1 / 2) - riemannR (2 ^ (2 * l) * x - 1 / 2)|
          ≤ (2 : ℝ)⁻¹ ^ (2 * l + 1) * 4 := mul_le_mul_of_nonneg_left hdiff_abs (by positivity)
        _ ≤ (4⁻¹ : ℝ) ^ l * 4 := mul_le_mul_of_nonneg_right hpow_le (by norm_num)
        _ = 4 * (4⁻¹ : ℝ) ^ l := mul_comm _ _
    have hlim : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, term l x) atTop (𝓝 (∑' l : ℕ, term l x)) :=
      hsum_term.hasSum.tendsto_sum_nat
    have hEq : -∑' l : ℕ, term l x = riemannRConj x := (riemannRConj_eq_neg_tsum_dyadic x).symm
    simpa only [partialSum, hEq] using hlim.neg
  have hle_top : ePVariationOn p riemannRConj (Set.Icc 0 2) ≤ ENNReal.ofReal (C ^ p) :=
    ePVariationOn_le_of_tendsto htend (Eventually.of_forall hpart_bound)
  exact hasFinitePVariationOn_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top)

private lemma hasFinitePVariationOn_riemannR_of_riemannPhi {p : ℝ} (hp : 0 ≤ p)
    (hPhi : HasFinitePVariationOn p riemannPhi (Set.Icc 0 2)) :
    HasFinitePVariationOn p riemannR (Set.Icc 0 2) := by
  have hpi : HasFinitePVariationOn p ((Real.pi : ℂ) • riemannPhi) (Set.Icc 0 2) :=
    hPhi.const_smul hp (Real.pi : ℂ)
  have hre : HasFinitePVariationOn p (Complex.reCLM ∘ ((Real.pi : ℂ) • riemannPhi)) (Set.Icc 0 2) :=
    Complex.reCLM.hasFinitePVariationOn_comp hp hpi
  have heq : (Complex.reCLM ∘ ((Real.pi : ℂ) • riemannPhi)) = riemannR := by
    funext x
    change Complex.reCLM ((Real.pi : ℂ) * riemannPhi x) = riemannR x
    rw [Complex.reCLM_apply, re_pi_mul_riemannPhi]
  rwa [heq] at hre

private lemma hasFinitePVariationOn_riemannPhi_of_riemannR_and_conj {p : ℝ} (hp : 1 ≤ p)
    (hR : HasFinitePVariationOn p riemannR (Set.Icc 0 2))
    (hRc : HasFinitePVariationOn p riemannRConj (Set.Icc 0 2)) :
    HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hR_c : HasFinitePVariationOn p (Complex.ofRealCLM ∘ riemannR) (Set.Icc 0 2) :=
    Complex.ofRealCLM.hasFinitePVariationOn_comp hp0 hR
  have hRc_c : HasFinitePVariationOn p (Complex.ofRealCLM ∘ riemannRConj) (Set.Icc 0 2) :=
    Complex.ofRealCLM.hasFinitePVariationOn_comp hp0 hRc
  have hI_c :
      HasFinitePVariationOn p (Complex.I • (Complex.ofRealCLM ∘ riemannRConj)) (Set.Icc 0 2) :=
    hRc_c.const_smul hp0 Complex.I
  have hsum : HasFinitePVariationOn p
      ((Complex.ofRealCLM ∘ riemannR) + Complex.I • (Complex.ofRealCLM ∘ riemannRConj))
      (Set.Icc 0 2) :=
    hR_c.add hI_c hp
  have hscaled := hsum.const_smul hp0 (Real.pi : ℂ)⁻¹
  have heq : ((Real.pi : ℂ)⁻¹ •
      ((Complex.ofRealCLM ∘ riemannR) + Complex.I • (Complex.ofRealCLM ∘ riemannRConj))) =
      riemannPhi := by
    funext x
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, ← pi_mul_riemannPhi x]
    rw [inv_mul_cancel_left₀ hpiC]
  rwa [heq] at hscaled

/-- `riemannPhi` does not have finite `1`-variation on `[0, 2]`. -/
theorem not_hasFinitePVariationOn_one_riemannPhi :
    ¬ HasFinitePVariationOn 1 riemannPhi (Set.Icc 0 2) :=
  not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds zero_lt_one (by norm_num)

/-- Riemann's function `riemannR` does not have finite `1`-variation on `[0, 2]`. -/
theorem not_hasFinitePVariationOn_one_riemannR :
    ¬ HasFinitePVariationOn 1 riemannR (Set.Icc 0 2) := by
  intro hR1
  have hR76 : HasFinitePVariationOn (7 / 6 : ℝ) riemannR (Set.Icc 0 2) :=
    hasFinitePVariationOn_of_lt le_rfl (by norm_num : (1 : ℝ) < 7 / 6) hR1
  have hRc76 : HasFinitePVariationOn (7 / 6 : ℝ) riemannRConj (Set.Icc 0 2) :=
    hasFinitePVariationOn_riemannRConj_of_riemannR (by norm_num) hR76
  have hPhi76 : HasFinitePVariationOn (7 / 6 : ℝ) riemannPhi (Set.Icc 0 2) :=
    hasFinitePVariationOn_riemannPhi_of_riemannR_and_conj (by norm_num) hR76 hRc76
  exact not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds (by norm_num) (by norm_num) hPhi76

/-- For every `1 ≤ p`, `riemannPhi` has finite $p$-variation on `[0, 2]` if and only if
`riemannR` has finite $p$-variation on `[0, 2]`. -/
theorem hasFinitePVariationOn_riemannPhi_iff_riemannR {p : ℝ} (hp : 1 ≤ p) :
    HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) ↔
      HasFinitePVariationOn p riemannR (Set.Icc 0 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · exact iff_of_false not_hasFinitePVariationOn_one_riemannPhi
      not_hasFinitePVariationOn_one_riemannR
  · refine ⟨hasFinitePVariationOn_riemannR_of_riemannPhi (zero_le_one.trans hp), fun hR ↦ ?_⟩
    exact hasFinitePVariationOn_riemannPhi_of_riemannR_and_conj hp hR
      (hasFinitePVariationOn_riemannRConj_of_riemannR hp_gt hR)

end ConjugateVariation

end Papers.arxiv_2608_21146
