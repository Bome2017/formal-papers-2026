module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.CoarseningRank
public import Papers.arxiv_2609_23922.Prelim
public import Papers.arxiv_2609_23922.MajorizationFloor

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Rényi Coarsening Inequality with Auxiliary Labels

This module formalizes `\label{thm:coarse}` of Jae Oh Woo's paper *"Rényi stability of $B_h$
sets: a two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`), establishing
the sharp quantitative Rényi coarsening inequality with $g$ auxiliary labels, the exact
characterization of equality for $g = 1$, and optimality of the universal constant $|2 - 2^\alpha|$.

## Main declarations

* `Papers.arxiv_2609_23922.coarse_ineq_of_nonneg`, `Papers.arxiv_2609_23922.coarse_ineq`:
  sharp coarsening inequality
  $|2 - 2^\alpha| T_{\alpha,g}(\pi) \le |\sum_u w_u^\alpha - \sum_{z,c} (\sum_{\pi(u)=z,
  \lambda(u)=c} w_u)^\alpha|$ for every countable weighted set and $g$-labelling $\lambda$.
* `Papers.arxiv_2609_23922.coarse_eq_iff_of_one`: for $g = 1$ and positive weights, equality
  holds if and only if every fibre of $\pi$ is either a subsingleton or a $2$-element fibre of
  constant weight.
* `Papers.arxiv_2609_23922.coarse_optimal`, `Papers.arxiv_2609_23922.coarse_optimal_const`:
  sharpness of the constant $|2 - 2^\alpha|$ for every $g \ge 1$ and $\alpha > 0$, $\alpha \ne 1$.
* `Papers.arxiv_2609_23922.powerSumLoss`: the $g$-list $\alpha$-power-sum loss
  $\mathcal{L}_{\alpha,g}(f)$.

## Source correspondence

* `\label{thm:coarse}` and `\label{eq:Lg}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section CoarseningInequality

private lemma twoAtom_defect_le {a b α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hb0 : 0 ≤ b) (hba : b ≤ a) :
    |(2 : ℝ) - (2 : ℝ) ^ α| * b ^ α ≤
      (if α < 1 then a ^ α + b ^ α - (a + b) ^ α else (a + b) ^ α - a ^ α - b ^ α) ∧
    (0 < b →
      ((if α < 1 then a ^ α + b ^ α - (a + b) ^ α else (a + b) ^ α - a ^ α - b ^ α) =
        |(2 : ℝ) - (2 : ℝ) ^ α| * b ^ α ↔ a = b)) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp [Real.zero_rpow hα0.ne', add_zero]
  · have ha_pos : 0 < a := hb_pos.trans_le hba
    let t : ℝ := a / b
    have ht1 : 1 ≤ t := (one_le_div hb_pos).mpr hba
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have ha_eq : a = b * t := (mul_div_cancel₀ a hb_pos.ne').symm
    have hab_eq : a + b = b * (t + 1) := by rw [ha_eq]; ring
    have ha_pow : a ^ α = b ^ α * t ^ α := by
      rw [ha_eq, Real.mul_rpow hb_pos.le ht0.le]
    have hab_pow : (a + b) ^ α = b ^ α * (t + 1) ^ α := by
      rw [hab_eq, Real.mul_rpow hb_pos.le (by linarith)]
    have hb_pow_pos : 0 < b ^ α := Real.rpow_pos_of_pos hb_pos α
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have h2pow : (2 : ℝ) ^ α < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
      have habs2 : |(2 : ℝ) - (2 : ℝ) ^ α| = 2 - (2 : ℝ) ^ α := abs_of_pos (sub_pos.mpr h2pow)
      let ψ : ℝ → ℝ := fun x ↦ x ^ α + 1 - (x + 1) ^ α
      have hcont : ContinuousOn ψ (Set.Ici 1) :=
        ((continuousOn_id.rpow_const fun x hx ↦
          Or.inl (lt_of_lt_of_le zero_lt_one hx).ne').add continuousOn_const).sub
          ((continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦
            Or.inl (by have : (1 : ℝ) ≤ x := hx; dsimp; linarith))
      have hderiv : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv ψ x := by
        intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := zero_lt_one.trans hx
        have hx1 : 0 < x + 1 := by linarith
        have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ α + 1) (α * x ^ (α - 1)) x := by
          simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).add_const 1
        have hd2 : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ α) (α * (x + 1) ^ (α - 1)) x := by
          simpa using ((hasDerivAt_id x).add_const 1).rpow_const (Or.inl hx1.ne')
        have hd : HasDerivAt ψ (α * (x ^ (α - 1) - (x + 1) ^ (α - 1))) x := by
          convert hd1.sub hd2 using 1
          ring
        rw [hd.deriv]
        exact mul_pos hα0 (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx0 (lt_add_one x)
          (sub_neg.mpr hlt)))
      have hmono : StrictMonoOn ψ (Set.Ici 1) :=
        strictMonoOn_of_deriv_pos (convex_Ici 1) hcont hderiv
      have hψ1 : ψ 1 = 2 - (2 : ℝ) ^ α := by dsimp [ψ]; norm_num
      have hψ_le : 2 - (2 : ℝ) ^ α ≤ ψ t := hψ1 ▸ hmono.monotoneOn le_rfl ht1 ht1
      have hdiff : a ^ α + b ^ α - (a + b) ^ α = b ^ α * ψ t := by
        rw [ha_pow, hab_pow]; dsimp only [ψ]; ring
      rw [ite_eq_left hlt, habs2, hdiff]
      refine ⟨by linarith [mul_le_mul_of_nonneg_left hψ_le hb_pow_pos.le], fun _ ↦ ?_⟩
      rw [mul_comm (2 - (2 : ℝ) ^ α), mul_right_inj' hb_pow_pos.ne', ← hψ1,
        hmono.injOn.eq_iff ht1 le_rfl]
      exact ⟨fun ht_eq ↦ by rw [ha_eq, ht_eq, mul_one],
        fun hab_eq ↦ div_eq_one_iff_eq hb_pos.ne' |>.mpr hab_eq⟩
    · have h2pow : 2 < (2 : ℝ) ^ α := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt
      have habs2 : |(2 : ℝ) - (2 : ℝ) ^ α| = (2 : ℝ) ^ α - 2 := by
        rw [abs_sub_comm (2 : ℝ) ((2 : ℝ) ^ α)]; exact abs_of_pos (sub_pos.mpr h2pow)
      let φ : ℝ → ℝ := fun x ↦ (x + 1) ^ α - x ^ α - 1
      have hcont : ContinuousOn φ (Set.Ici 1) :=
        (((continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦
          Or.inl (by have : (1 : ℝ) ≤ x := hx; dsimp; linarith)).sub
          (continuousOn_id.rpow_const fun x hx ↦
            Or.inl (lt_of_lt_of_le zero_lt_one hx).ne')).sub continuousOn_const
      have hderiv : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv φ x := by
        intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := zero_lt_one.trans hx
        have hx1 : 0 < x + 1 := by linarith
        have hd1 : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ α) (α * (x + 1) ^ (α - 1)) x := by
          simpa using ((hasDerivAt_id x).add_const 1).rpow_const (Or.inl hx1.ne')
        have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
        have hd : HasDerivAt φ (α * ((x + 1) ^ (α - 1) - x ^ (α - 1))) x := by
          convert (hd1.sub hd2).sub_const 1 using 1
          ring
        rw [hd.deriv]
        exact mul_pos hα0 (sub_pos.mpr (Real.rpow_lt_rpow hx0.le (lt_add_one x)
          (sub_pos.mpr hgt)))
      have hmono : StrictMonoOn φ (Set.Ici 1) :=
        strictMonoOn_of_deriv_pos (convex_Ici 1) hcont hderiv
      have hφ1 : φ 1 = (2 : ℝ) ^ α - 2 := by dsimp [φ]; norm_num; ring
      have hφ_le : (2 : ℝ) ^ α - 2 ≤ φ t := hφ1 ▸ hmono.monotoneOn le_rfl ht1 ht1
      have hdiff : (a + b) ^ α - a ^ α - b ^ α = b ^ α * φ t := by
        rw [ha_pow, hab_pow]; dsimp only [φ]; ring
      rw [ite_eq_right (not_lt.mpr hgt.le), habs2, hdiff]
      refine ⟨by linarith [mul_le_mul_of_nonneg_left hφ_le hb_pow_pos.le], fun _ ↦ ?_⟩
      rw [mul_comm ((2 : ℝ) ^ α - 2), mul_right_inj' hb_pow_pos.ne', ← hφ1,
        hmono.injOn.eq_iff ht1 le_rfl]
      exact ⟨fun ht_eq ↦ by rw [ha_eq, ht_eq, mul_one],
        fun hab_eq ↦ div_eq_one_iff_eq hb_pos.ne' |>.mpr hab_eq⟩

private noncomputable def signedPowDefect (α a b : ℝ) : ℝ :=
  if α < 1 then a - b else b - a

private lemma signedPowDefect_finset_le {P : Type*} {v : P → ℝ} (hv : ∀ u, 0 ≤ v u)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (μ : P) (hμ : ∀ u, v u ≤ v μ)
    (S : Finset { u : P // u ≠ μ }) :
    |2 - 2 ^ α| * ∑ u ∈ S, v u.1 ^ α ≤
      signedPowDefect α
        (v μ ^ α + ∑ u ∈ S, v u.1 ^ α) ((v μ + ∑ u ∈ S, v u.1) ^ α) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [signedPowDefect]
  | @insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    set A : ℝ := v μ + ∑ u ∈ S, v u.1
    set B : ℝ := v μ ^ α + ∑ u ∈ S, v u.1 ^ α
    have hA_ge : v x.1 ≤ A := (hμ x.1).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ hv u.1))
    have htwo := (twoAtom_defect_le hα0 hα1 (hv x.1) hA_ge).1
    have hstep : |2 - 2 ^ α| * (v x.1 ^ α + ∑ u ∈ S, v u.1 ^ α) ≤
        signedPowDefect α (B + v x.1 ^ α) ((A + v x.1) ^ α) := by
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · rw [ite_eq_left hlt] at htwo
        simp only [signedPowDefect, hlt, ite_true] at ih ⊢
        linarith
      · rw [ite_eq_right (not_lt.mpr hgt.le)] at htwo
        simp only [signedPowDefect, not_lt.mpr hgt.le, ite_false] at ih ⊢
        linarith
    refine hstep.trans_eq ?_
    dsimp only [A, B]
    congr 1
    · ring
    · congr 1; ring

private lemma class_defect_le {P : Type*} {v : P → ℝ} (hv : ∀ u, 0 ≤ v u)
    (hsum : Summable v) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hpow : Summable (fun u ↦ v u ^ α)) :
    0 ≤ signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α) ∧
    (∀ μ : P, (∀ u, v u ≤ v μ) →
      |2 - 2 ^ α| * ∑' u : { u : P // u ≠ μ }, v u.1 ^ α ≤
        signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α)) := by
  classical
  by_cases hne : Nonempty P
  · obtain ⟨μ₀, hμ₀⟩ := exists_max_of_nonempty hv hsum
    have hfor_max : ∀ μ : P, (∀ u, v u ≤ v μ) →
        |2 - 2 ^ α| * ∑' u : { u : P // u ≠ μ }, v u.1 ^ α ≤
          signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α) := by
      intro μ hμ
      let P' := { u : P // u ≠ μ }
      have hsum_v' : Summable (fun u : P' ↦ v u.1) := hsum.comp_injective Subtype.coe_injective
      have hsum_pow' : Summable (fun u : P' ↦ v u.1 ^ α) :=
        hpow.comp_injective Subtype.coe_injective
      have hsplit_v : v μ + ∑' u : P', v u.1 = ∑' u : P, v u := by
        rw [← Summable.tsum_add_tsum_compl (s := ({μ} : Set P))
          (hsum.comp_injective Subtype.coe_injective) hsum_v',
          tsum_eq_single (⟨μ, rfl⟩ : ({μ} : Set P)) fun u hu ↦
            False.elim (hu (Subtype.ext u.2))]
        rfl
      have hsplit_pow : v μ ^ α + ∑' u : P', v u.1 ^ α = ∑' u : P, v u ^ α := by
        rw [← Summable.tsum_add_tsum_compl (s := ({μ} : Set P))
          (hpow.comp_injective Subtype.coe_injective) hsum_pow',
          tsum_eq_single (⟨μ, rfl⟩ : ({μ} : Set P)) fun u hu ↦
            False.elim (hu (Subtype.ext u.2))]
        rfl
      have ht_lhs : Tendsto (fun S : Finset P' ↦ |2 - 2 ^ α| * ∑ u ∈ S, v u.1 ^ α)
          atTop (𝓝 (|2 - 2 ^ α| * ∑' u : P', v u.1 ^ α)) :=
        tendsto_const_nhds.mul hsum_pow'.hasSum
      have ht_sum_v : Tendsto (fun S : Finset P' ↦ v μ + ∑ u ∈ S, v u.1)
          atTop (𝓝 (∑' u : P, v u)) := by
        rw [← hsplit_v]
        exact tendsto_const_nhds.add hsum_v'.hasSum
      have ht_rpow : Tendsto (fun S : Finset P' ↦ (v μ + ∑ u ∈ S, v u.1) ^ α)
          atTop (𝓝 ((∑' u : P, v u) ^ α)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousAt.tendsto.comp ht_sum_v
      have ht_sum_pow : Tendsto (fun S : Finset P' ↦ v μ ^ α + ∑ u ∈ S, v u.1 ^ α)
          atTop (𝓝 (∑' u : P, v u ^ α)) := by
        rw [← hsplit_pow]
        exact tendsto_const_nhds.add hsum_pow'.hasSum
      have ht_rhs : Tendsto (fun S : Finset P' ↦
          signedPowDefect α (v μ ^ α + ∑ u ∈ S, v u.1 ^ α) ((v μ + ∑ u ∈ S, v u.1) ^ α))
          atTop (𝓝 (signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α))) := by
        dsimp only [signedPowDefect]
        split_ifs
        · exact ht_sum_pow.sub ht_rpow
        · exact ht_rpow.sub ht_sum_pow
      exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs (signedPowDefect_finset_le hv hα0 hα1 μ hμ)
    have h0 : 0 ≤ signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α) :=
      (mul_nonneg (abs_nonneg _)
        (tsum_nonneg fun u : { u : P // u ≠ μ₀ } ↦ Real.rpow_nonneg (hv u.1) α)).trans
        (hfor_max μ₀ hμ₀)
    exact ⟨h0, hfor_max⟩
  · have : IsEmpty P := not_nonempty_iff.mp hne
    simp [signedPowDefect, Real.zero_rpow hα0.ne']

private lemma class_defect_eq_iff_of_pos {P : Type*} {v : P → ℝ}
    (hv : ∀ u, 0 < v u) (hsum : Summable v) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hpow : Summable (fun u ↦ v u ^ α)) (μ : P) (hμ : ∀ u, v u ≤ v μ) :
    signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α) =
        |2 - 2 ^ α| * ∑' u : { u : P // u ≠ μ }, v u.1 ^ α ↔
      Subsingleton P ∨ (Nat.card P = 2 ∧ ∀ x y : P, v x = v y) := by
  classical
  let P' := { u : P // u ≠ μ }
  have hsum_v' : Summable (fun u : P' ↦ v u.1) := hsum.comp_injective Subtype.coe_injective
  have hsum_pow' : Summable (fun u : P' ↦ v u.1 ^ α) := hpow.comp_injective Subtype.coe_injective
  by_cases hsub : Subsingleton P
  · have : Subsingleton P := hsub
    have : IsEmpty P' := ⟨fun u ↦ u.2 (Subsingleton.elim u.1 μ)⟩
    have htsum_v : ∑' u : P, v u = v μ :=
      tsum_eq_single μ fun u hu ↦ False.elim (hu (Subsingleton.elim u μ))
    have htsum_pow : ∑' u : P, v u ^ α = v μ ^ α :=
      tsum_eq_single μ fun u hu ↦ False.elim (hu (Subsingleton.elim u μ))
    simp [htsum_v, htsum_pow, signedPowDefect, hsub]
  · obtain ⟨x₁, y₁, hxy₁⟩ := not_subsingleton_iff_nontrivial.mp hsub |>.exists_pair_ne
    have hex1 : ∃ u₁ : P, u₁ ≠ μ := by
      by_cases hx : x₁ = μ
      · exact ⟨y₁, hx ▸ hxy₁.symm⟩
      · exact ⟨x₁, hx⟩
    obtain ⟨u₁, hu₁⟩ := hex1
    let u₁' : P' := ⟨u₁, hu₁⟩
    by_cases hsub' : Subsingleton P'
    · have : Subsingleton P' := hsub'
      have : Nonempty P' := ⟨u₁'⟩
      have : Nonempty { u : P // u = μ } := ⟨⟨μ, rfl⟩⟩
      have hfinP : Finite P :=
        Finite.of_equiv ({ u : P // u = μ } ⊕ P') (Equiv.sumCompl (· = μ))
      have hcard2 : Nat.card P = 2 := by
        have h1 : Nat.card { u : P // u = μ } = 1 := Nat.card_unique
        have h2 : Nat.card P' = 1 := Nat.card_unique
        exact (Nat.card_congr (Equiv.sumCompl (· = μ)).symm).trans (by rw [Nat.card_sum, h1, h2])
      have hP_eq : ∀ x : P, x = μ ∨ x = u₁ := fun x ↦ by
        by_cases hx : x = μ
        · exact Or.inl hx
        · exact Or.inr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P') u₁'))
      have htsum_P'_v : ∑' u : P', v u.1 = v u₁ :=
        tsum_eq_single u₁' fun u hu ↦ False.elim (hu (Subsingleton.elim u u₁'))
      have htsum_P' : ∑' u : P', v u.1 ^ α = v u₁ ^ α :=
        tsum_eq_single u₁' fun u hu ↦ False.elim (hu (Subsingleton.elim u u₁'))
      have htsum_v : ∑' u : P, v u = v μ + v u₁ := by
        rw [← Summable.tsum_add_tsum_compl (f := v) (s := { u : P | u = μ })
          (hsum.comp_injective Subtype.coe_injective) hsum_v']
        have hμ_single : (∑' u : { u : P // u = μ }, v u.1) = v μ :=
          tsum_eq_single (⟨μ, rfl⟩ : { u : P // u = μ })
            fun u hu ↦ False.elim (hu (Subtype.ext u.2))
        exact congrArg₂ (· + ·) hμ_single htsum_P'_v
      have htsum_pow : ∑' u : P, v u ^ α = v μ ^ α + v u₁ ^ α := by
        rw [← Summable.tsum_add_tsum_compl (f := fun u : P ↦ v u ^ α) (s := { u : P | u = μ })
          (hpow.comp_injective Subtype.coe_injective) hsum_pow']
        have hμ_single : (∑' u : { u : P // u = μ }, v u.1 ^ α) = v μ ^ α :=
          tsum_eq_single (⟨μ, rfl⟩ : { u : P // u = μ })
            fun u hu ↦ False.elim (hu (Subtype.ext u.2))
        exact congrArg₂ (· + ·) hμ_single htsum_P'
      rw [htsum_v, htsum_pow, htsum_P']
      have htwo := (twoAtom_defect_le hα0 hα1 (hv u₁).le (hμ u₁)).2 (hv u₁)
      have hiff_eq : signedPowDefect α (v μ ^ α + v u₁ ^ α) ((v μ + v u₁) ^ α) =
          |2 - 2 ^ α| * v u₁ ^ α ↔ v μ = v u₁ := by
        rcases lt_or_gt_of_ne hα1 with hlt | hgt
        · simpa [signedPowDefect, hlt] using htwo
        · rw [sub_sub] at htwo
          simpa [signedPowDefect, not_lt.mpr hgt.le, sub_sub] using htwo
      rw [hiff_eq]
      refine ⟨fun hveq ↦ Or.inr ⟨hcard2, fun x y ↦ ?_⟩, ?_⟩
      · rcases hP_eq x with rfl | rfl <;> rcases hP_eq y with rfl | rfl <;>
          first | rfl | exact hveq | exact hveq.symm
      · rintro (habs | ⟨_, hconst⟩)
        · exact absurd habs hsub
        · exact hconst μ u₁
    · obtain ⟨a', b', hab'⟩ := not_subsingleton_iff_nontrivial.mp hsub' |>.exists_pair_ne
      let u₂' : P' := if a' = u₁' then b' else a'
      have hu₁₂ : u₁' ≠ u₂' := by
        dsimp only [u₂']; split_ifs with h
        · exact h ▸ hab'
        · exact Ne.symm h
      have hcard_ne2 : Nat.card P ≠ 2 := by
        intro h2
        have hfinP : Finite P := Nat.finite_of_card_ne_zero (by omega)
        have : Nonempty { u : P // u = μ } := ⟨⟨μ, rfl⟩⟩
        have h1 : Nat.card { u : P // u = μ } = 1 := Nat.card_unique
        have heq : Nat.card P = 1 + Nat.card P' :=
          (Nat.card_congr (Equiv.sumCompl (· = μ)).symm).trans (by rw [Nat.card_sum, h1])
        have hle1 : Nat.card P' ≤ 1 := by omega
        exact hsub' (Finite.card_le_one_iff_subsingleton.mp hle1)
      have hstrict : |2 - 2 ^ α| * ∑' u : P', v u.1 ^ α <
          signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α) := by
        let R := { u : P' // u ≠ u₁' ∧ u ≠ u₂' }
        have hA_gt : v u₂'.1 < v μ + v u₁'.1 :=
          lt_of_le_of_lt (hμ u₂'.1) (lt_add_of_pos_right _ (hv u₁'.1))
        have htwo_strict : |2 - 2 ^ α| * v u₂'.1 ^ α <
            signedPowDefect α ((v μ + v u₁'.1) ^ α + v u₂'.1 ^ α)
              ((v μ + v u₁'.1 + v u₂'.1) ^ α) := by
          have h2 := twoAtom_defect_le hα0 hα1 (hv u₂'.1).le hA_gt.le
          refine lt_of_le_of_ne ?_ ?_
          · rcases lt_or_gt_of_ne hα1 with hlt | hgt
            · simpa [signedPowDefect, hlt] using h2.1
            · rw [sub_sub] at h2
              simpa [signedPowDefect, not_lt.mpr hgt.le, sub_sub] using h2.1
          · intro heq
            have heq' : v μ + v u₁'.1 = v u₂'.1 := by
              rcases lt_or_gt_of_ne hα1 with hlt | hgt
              · exact (h2.2 (hv u₂'.1)).mp (by simpa [signedPowDefect, hlt] using heq.symm)
              · rw [sub_sub] at h2
                exact (h2.2 (hv u₂'.1)).mp
                  (by simpa [signedPowDefect, not_lt.mpr hgt.le, sub_sub] using heq.symm)
            exact hA_gt.ne' heq'
        have htwo1 := (twoAtom_defect_le hα0 hα1 (hv u₁'.1).le (hμ u₁'.1)).1
        have hbase_strict : |2 - 2 ^ α| * (v u₁'.1 ^ α + v u₂'.1 ^ α) <
            signedPowDefect α (v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α)
              ((v μ + v u₁'.1 + v u₂'.1) ^ α) := by
          rcases lt_or_gt_of_ne hα1 with hlt | hgt
          · rw [ite_eq_left hlt] at htwo1
            simp only [signedPowDefect, hlt, ite_true] at htwo_strict ⊢
            linarith
          · rw [ite_eq_right (not_lt.mpr hgt.le)] at htwo1
            simp only [signedPowDefect, not_lt.mpr hgt.le, ite_false] at htwo_strict ⊢
            linarith
        let δ : ℝ := signedPowDefect α (v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α)
          ((v μ + v u₁'.1 + v u₂'.1) ^ α) - |2 - 2 ^ α| * (v u₁'.1 ^ α + v u₂'.1 ^ α)
        have hδ_pos : 0 < δ := sub_pos.mpr hbase_strict
        have hfin_ind : ∀ S : Finset R,
            |2 - 2 ^ α| * (v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α) + δ ≤
              signedPowDefect α (v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α)
                ((v μ + v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1) ^ α) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, add_zero, δ]
            linarith
          | @insert x S hx ih =>
            simp only [Finset.sum_insert hx]
            set A : ℝ := v μ + v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1
            set B : ℝ := v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α
            have hA_ge : v x.1.1 ≤ A := (hμ x.1.1).trans (by
              have hnn : 0 ≤ v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1 :=
                add_nonneg (add_nonneg (hv _).le (hv _).le)
                  (Finset.sum_nonneg fun u _ ↦ (hv _).le)
              linarith)
            have htwo := (twoAtom_defect_le hα0 hα1 (hv x.1.1).le hA_ge).1
            have hstep : |2 - 2 ^ α| * (v u₁'.1 ^ α + v u₂'.1 ^ α +
                  (v x.1.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α)) + δ ≤
                signedPowDefect α (B + v x.1.1 ^ α) ((A + v x.1.1) ^ α) := by
              rcases lt_or_gt_of_ne hα1 with hlt | hgt
              · rw [ite_eq_left hlt] at htwo
                simp only [signedPowDefect, hlt, ite_true] at ih ⊢
                linarith
              · rw [ite_eq_right (not_lt.mpr hgt.le)] at htwo
                simp only [signedPowDefect, not_lt.mpr hgt.le, ite_false] at ih ⊢
                linarith
            refine hstep.trans_eq ?_
            dsimp only [A, B]
            congr 1
            · ring
            · congr 1; ring
        have hsum_vR : Summable (fun u : R ↦ v u.1.1) :=
          hsum_v'.comp_injective Subtype.coe_injective
        have hsum_powR : Summable (fun u : R ↦ v u.1.1 ^ α) :=
          hsum_pow'.comp_injective Subtype.coe_injective
        have hP'_split_v : v u₁'.1 + v u₂'.1 + ∑' u : R, v u.1.1 = ∑' u : P', v u.1 := by
          have hsub_sum : Summable (fun u : { u : P' // u = u₁' ∨ u = u₂' } ↦ v u.1.1) :=
            hsum_v'.comp_injective Subtype.coe_injective
          have hsub_compl : Summable (fun u : { u : P' // ¬ (u = u₁' ∨ u = u₂') } ↦ v u.1.1) :=
            hsum_v'.comp_injective Subtype.coe_injective
          rw [← Summable.tsum_add_tsum_compl (f := fun u : P' ↦ v u.1)
            (s := { u : P' | u = u₁' ∨ u = u₂' }) hsub_sum hsub_compl]
          have h12 : (∑' u : { u : P' // u = u₁' ∨ u = u₂' }, v u.1.1) = v u₁'.1 + v u₂'.1 := by
            let e2 : Bool ≃ { u : P' // u = u₁' ∨ u = u₂' } :=
              { toFun := fun b ↦ if b then ⟨u₁', Or.inl rfl⟩ else ⟨u₂', Or.inr rfl⟩
                invFun := fun u ↦ decide (u.1 = u₁')
                left_inv := fun b ↦ by cases b <;> simp [hu₁₂.symm]
                right_inv := fun ⟨u, hu⟩ ↦ by
                  rcases hu with rfl | rfl
                  · simp
                  · simp [hu₁₂.symm] }
            rw [← e2.tsum_eq, tsum_fintype, Fintype.sum_bool]
            simp [e2]
          have hR_eq : (∑' u : { u : P' // ¬ (u = u₁' ∨ u = u₂') }, v u.1.1) =
              ∑' u : R, v u.1.1 := by
            let eR : R ≃ { u : P' // ¬ (u = u₁' ∨ u = u₂') } :=
              { toFun := fun u ↦ ⟨u.1, not_or.mpr u.2⟩
                invFun := fun u ↦ ⟨u.1, not_or.mp u.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            exact eR.symm.tsum_eq (fun u ↦ v u.1.1)
          exact (congrArg₂ (· + ·) h12 hR_eq).symm
        have hP'_split_pow :
            v u₁'.1 ^ α + v u₂'.1 ^ α + ∑' u : R, v u.1.1 ^ α = ∑' u : P', v u.1 ^ α := by
          have hsub_sum : Summable (fun u : { u : P' // u = u₁' ∨ u = u₂' } ↦ v u.1.1 ^ α) :=
            hsum_pow'.comp_injective Subtype.coe_injective
          have hsub_compl :
              Summable (fun u : { u : P' // ¬ (u = u₁' ∨ u = u₂') } ↦ v u.1.1 ^ α) :=
            hsum_pow'.comp_injective Subtype.coe_injective
          rw [← Summable.tsum_add_tsum_compl (f := fun u : P' ↦ v u.1 ^ α)
            (s := { u : P' | u = u₁' ∨ u = u₂' }) hsub_sum hsub_compl]
          have h12 : (∑' u : { u : P' // u = u₁' ∨ u = u₂' }, v u.1.1 ^ α) =
              v u₁'.1 ^ α + v u₂'.1 ^ α := by
            let e2 : Bool ≃ { u : P' // u = u₁' ∨ u = u₂' } :=
              { toFun := fun b ↦ if b then ⟨u₁', Or.inl rfl⟩ else ⟨u₂', Or.inr rfl⟩
                invFun := fun u ↦ decide (u.1 = u₁')
                left_inv := fun b ↦ by cases b <;> simp [hu₁₂.symm]
                right_inv := fun ⟨u, hu⟩ ↦ by
                  rcases hu with rfl | rfl
                  · simp
                  · simp [hu₁₂.symm] }
            rw [← e2.tsum_eq, tsum_fintype, Fintype.sum_bool]
            simp [e2]
          have hR_eq : (∑' u : { u : P' // ¬ (u = u₁' ∨ u = u₂') }, v u.1.1 ^ α) =
              ∑' u : R, v u.1.1 ^ α := by
            let eR : R ≃ { u : P' // ¬ (u = u₁' ∨ u = u₂') } :=
              { toFun := fun u ↦ ⟨u.1, not_or.mpr u.2⟩
                invFun := fun u ↦ ⟨u.1, not_or.mp u.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            exact eR.symm.tsum_eq (fun u ↦ v u.1.1 ^ α)
          exact (congrArg₂ (· + ·) h12 hR_eq).symm
        have hP_split_v : v μ + (v u₁'.1 + v u₂'.1 + ∑' u : R, v u.1.1) = ∑' u : P, v u := by
          rw [hP'_split_v, ← Summable.tsum_add_tsum_compl (f := v) (s := { u : P | u = μ })
            (hsum.comp_injective Subtype.coe_injective) hsum_v']
          have hμ_single : (∑' u : { u : P // u = μ }, v u.1) = v μ :=
            tsum_eq_single (⟨μ, rfl⟩ : { u : P // u = μ })
              fun u hu ↦ False.elim (hu (Subtype.ext u.2))
          exact (congrArg₂ (· + ·) hμ_single rfl).symm
        have hP_split_pow :
            v μ ^ α + (v u₁'.1 ^ α + v u₂'.1 ^ α + ∑' u : R, v u.1.1 ^ α) = ∑' u : P, v u ^ α := by
          rw [hP'_split_pow, ← Summable.tsum_add_tsum_compl (f := fun u : P ↦ v u ^ α)
            (s := { u : P | u = μ }) (hpow.comp_injective Subtype.coe_injective) hsum_pow']
          have hμ_single : (∑' u : { u : P // u = μ }, v u.1 ^ α) = v μ ^ α :=
            tsum_eq_single (⟨μ, rfl⟩ : { u : P // u = μ })
              fun u hu ↦ False.elim (hu (Subtype.ext u.2))
          exact (congrArg₂ (· + ·) hμ_single rfl).symm
        have ht_lhs : Tendsto (fun S : Finset R ↦
            |2 - 2 ^ α| * (v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α) + δ)
            atTop (𝓝 (|2 - 2 ^ α| * ∑' u : P', v u.1 ^ α + δ)) := by
          rw [← hP'_split_pow]
          exact (tendsto_const_nhds.mul (tendsto_const_nhds.add hsum_powR.hasSum)).add
            tendsto_const_nhds
        have ht_sum_v : Tendsto (fun S : Finset R ↦
            v μ + v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1) atTop (𝓝 (∑' u : P, v u)) := by
          rw [← hP_split_v, ← add_assoc, ← add_assoc]
          exact tendsto_const_nhds.add hsum_vR.hasSum
        have ht_rpow : Tendsto (fun S : Finset R ↦
            (v μ + v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1) ^ α)
            atTop (𝓝 ((∑' u : P, v u) ^ α)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousAt.tendsto.comp ht_sum_v
        have ht_sum_pow : Tendsto (fun S : Finset R ↦
            v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α)
            atTop (𝓝 (∑' u : P, v u ^ α)) := by
          rw [← hP_split_pow, ← add_assoc, ← add_assoc]
          exact tendsto_const_nhds.add hsum_powR.hasSum
        have ht_rhs : Tendsto (fun S : Finset R ↦ signedPowDefect α
            (v μ ^ α + v u₁'.1 ^ α + v u₂'.1 ^ α + ∑ u ∈ S, v u.1.1 ^ α)
            ((v μ + v u₁'.1 + v u₂'.1 + ∑ u ∈ S, v u.1.1) ^ α))
            atTop (𝓝 (signedPowDefect α (∑' u, v u ^ α) ((∑' u, v u) ^ α))) := by
          dsimp only [signedPowDefect]
          split_ifs
          · exact ht_sum_pow.sub ht_rpow
          · exact ht_rpow.sub ht_sum_pow
        have hle_δ := le_of_tendsto_of_tendsto' ht_lhs ht_rhs hfin_ind
        linarith
      exact ⟨fun heq ↦ False.elim (hstrict.ne heq.symm),
        fun h ↦ False.elim (h.elim hsub fun ⟨hcard, _⟩ ↦ hcard_ne2 hcard)⟩

private lemma summable_class_sum_rpow {W Z : Type*} {g : ℕ} {w : W → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) (lab : W → Fin g) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hpow : Summable (fun u ↦ w u ^ α)) :
    Summable (fun zc : Z × Fin g ↦
      (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) := by
  classical
  let f : Z × Fin g → W → ℝ := fun zc u ↦ if π u = zc.1 ∧ lab u = zc.2 then w u else 0
  have hsub_eq : ∀ zc : Z × Fin g,
      (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) = ∑' u, f zc u := fun zc ↦
    (tsum_subtype { u : W | π u = zc.1 ∧ lab u = zc.2 } w).trans
      (tsum_congr fun u ↦ by simp [f, Set.indicator_apply])
  suffices h : Summable (fun zc : Z × Fin g ↦ (∑' u, f zc u) ^ α) from
    h.congr fun zc ↦ by rw [hsub_eq zc]
  have hf_nn : ∀ zc u, 0 ≤ f zc u := fun zc u ↦ by
    dsimp only [f]; split_ifs <;> [exact hw u; exact le_rfl]
  have hf_sum : ∀ zc, Summable (f zc) := fun zc ↦
    Summable.of_nonneg_of_le (hf_nn zc) (fun u ↦ by
      dsimp only [f]; split_ifs <;> [exact le_rfl; exact hw u]) hsum
  have hf_pow_sum : ∀ zc, Summable (fun u ↦ f zc u ^ α) := fun zc ↦ by
    refine Summable.of_nonneg_of_le (fun u ↦ Real.rpow_nonneg (hf_nn zc u) α) (fun u ↦ ?_) hpow
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · rw [Real.zero_rpow hα0.ne']
      exact Real.rpow_nonneg (hw u) α
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hbound : ∀ zc : Z × Fin g, (∑' u, f zc u) ^ α ≤ ∑' u, f zc u ^ α := by
      intro zc
      have h0 := (class_defect_le (hf_nn zc) (hf_sum zc) hα0 hα1 (hf_pow_sum zc)).1
      simp only [signedPowDefect, hlt, ite_true, sub_nonneg] at h0
      exact h0
    have hsum_rhs : Summable (fun zc : Z × Fin g ↦ ∑' u, f zc u ^ α) := by
      let π' : W → Z × Fin g := fun u ↦ (π u, lab u)
      have hfib_eq : ∀ zc : Z × Fin g, (∑' u, f zc u ^ α) = ∑' u : π' ⁻¹' {zc}, w u.1 ^ α := by
        intro zc
        refine (tsum_congr fun u ↦ ?_).trans
          (tsum_subtype (π' ⁻¹' {zc}) (fun u : W ↦ w u ^ α)).symm
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
          f, π', Prod.ext_iff]
        split_ifs <;> simp [Real.zero_rpow hα0.ne']
      have hfib_sum : Summable (fun zc : Z × Fin g ↦ ∑' u : π' ⁻¹' {zc}, w u.1 ^ α) := by
        have hsig : Summable (fun p : Σ zc : Z × Fin g, π' ⁻¹' {zc} ↦ w p.2.1 ^ α) :=
          (Equiv.sigmaFiberEquiv π').summable_iff.mpr hpow
        exact hsig.sigma
      exact hfib_sum.congr fun zc ↦ (hfib_eq zc).symm
    exact Summable.of_nonneg_of_le (fun zc ↦ Real.rpow_nonneg (tsum_nonneg (hf_nn zc)) α)
      hbound hsum_rhs
  · set M : ℝ := ∑' u, w u
    have hbound : ∀ zc : Z × Fin g, (∑' u, f zc u) ^ α ≤ M ^ (α - 1) * ∑' u, f zc u := by
      intro zc
      have hle : ∑' u, f zc u ≤ M :=
        (hf_sum zc).tsum_le_tsum
          (fun u ↦ by dsimp only [f]; split_ifs <;> [exact le_rfl; exact hw u]) hsum
      have h0 : 0 ≤ ∑' u, f zc u := tsum_nonneg (hf_nn zc)
      rcases eq_or_lt_of_le h0 with hS0 | hS_pos
      · rw [← hS0, Real.zero_rpow hα0.ne', mul_zero]
      · have hsplit : (∑' u, f zc u) ^ α =
            (∑' u, f zc u) ^ (α - 1) * ∑' u, f zc u := by
          conv_lhs => rw [show α = (α - 1) + 1 by ring,
            Real.rpow_add hS_pos (α - 1) 1, Real.rpow_one]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hS_pos.le hle (sub_nonneg.mpr hgt.le)) hS_pos.le
    have hsum_rhs : Summable (fun zc : Z × Fin g ↦ M ^ (α - 1) * ∑' u, f zc u) := by
      let π' : W → Z × Fin g := fun u ↦ (π u, lab u)
      have hfib_eq : ∀ zc : Z × Fin g, (∑' u, f zc u) = ∑' u : π' ⁻¹' {zc}, w u.1 := by
        intro zc
        refine (tsum_congr fun u ↦ ?_).trans (tsum_subtype (π' ⁻¹' {zc}) w).symm
        simp [Set.indicator_apply, f, π', Prod.ext_iff]
      have hfib_sum : Summable (fun zc : Z × Fin g ↦ ∑' u : π' ⁻¹' {zc}, w u.1) := by
        have hsig : Summable (fun p : Σ zc : Z × Fin g, π' ⁻¹' {zc} ↦ w p.2.1) :=
          (Equiv.sigmaFiberEquiv π').summable_iff.mpr hsum
        exact hsig.sigma
      exact (hfib_sum.congr fun zc ↦ (hfib_eq zc).symm).const_smul (M ^ (α - 1))
    exact Summable.of_nonneg_of_le (fun zc ↦ Real.rpow_nonneg (tsum_nonneg (hf_nn zc)) α)
      hbound hsum_rhs

private lemma fibre_pow_eq_top_add_excess {W Z : Type*} {g : ℕ}
    {w : W → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (z : Z)
    {α : ℝ} (hα : 0 < α) (hpow : Summable (fun u ↦ w u ^ α))
    (r : { u : W // π u = z ∧ 0 < w u } → ℕ) (hr : Function.Injective r) :
    (∑' u : { u : W // π u = z }, w u.1 ^ α) =
      (∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ α) +
        ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0 := by
  classical
  let F := { u : W // π u = z }
  let P := { u : W // π u = z ∧ 0 < w u }
  let v : P → ℝ := fun x ↦ w x.1
  have hv_pos : ∀ x : P, 0 < v x := fun x ↦ x.2.2
  have hsumP : Summable v := hsum.comp_injective Subtype.coe_injective
  have hpowP : Summable (fun x : P ↦ v x ^ α) := hpow.comp_injective Subtype.coe_injective
  have hfin : ∀ x : P, { y : P | v x ≤ v y }.Finite :=
    fun x ↦ finite_const_le_of_summable (fun y ↦ (hv_pos y).le) hsumP (hv_pos x)
  have hF_eq_P : (∑' u : F, w u.1 ^ α) = ∑' x : P, v x ^ α := by
    let embPF : P → F := fun x ↦ ⟨x.1, x.2.1⟩
    have hemb_inj : Function.Injective embPF :=
      fun x₁ x₂ h ↦ Subtype.ext (Subtype.mk.inj h)
    refine (Function.Injective.tsum_eq (f := fun u : F ↦ w u.1 ^ α) hemb_inj fun u hu ↦ ?_).symm
    by_cases hpos : 0 < w u.1
    · exact ⟨⟨u.1, u.2, hpos⟩, Subtype.ext rfl⟩
    · rw [Function.mem_support, le_antisymm (not_lt.mp hpos) (hw u.1),
        Real.zero_rpow hα.ne'] at hu
      exact False.elim (hu rfl)
  have hsplitP : (∑' x : P, v x ^ α) =
      (∑' x : { x : P // weightDescRank v r x < g }, v x.1 ^ α) +
        ∑' x : { x : P // g ≤ weightDescRank v r x }, v x.1 ^ α := by
    have h1 : Summable (fun x : { x : P // weightDescRank v r x < g } ↦ v x.1 ^ α) :=
      hpowP.comp_injective Subtype.coe_injective
    have h2 : Summable (fun x : { x : P // ¬ weightDescRank v r x < g } ↦ v x.1 ^ α) :=
      hpowP.comp_injective Subtype.coe_injective
    rw [← Summable.tsum_add_tsum_compl (f := fun x : P ↦ v x ^ α)
      (s := { x : P | weightDescRank v r x < g }) h1 h2]
    change (∑' x : { x : P // weightDescRank v r x < g }, v x.1 ^ α) +
        (∑' x : { x : P // ¬ weightDescRank v r x < g }, v x.1 ^ α) = _
    congr 1
    let eGE : { x : P // g ≤ weightDescRank v r x } ≃
        { x : P // ¬ weightDescRank v r x < g } :=
      { toFun := fun x ↦ ⟨x.1, not_lt.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, not_lt.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact eGE.symm.tsum_eq (fun x ↦ v x.1 ^ α)
  let Top := { x : P // weightDescRank v r x < g }
  let φ : Top → Fin g := fun x ↦ ⟨weightDescRank v r x.1, x.2⟩
  have hφ_inj : Function.Injective φ :=
    fun x₁ x₂ h ↦ Subtype.ext (weightDescRank_injective hfin hr (Fin.mk.inj h))
  have hTop_fin : Finite Top := Finite.of_injective φ hφ_inj
  have : Fintype Top := Fintype.ofFinite Top
  have hTop_eq : (∑' x : Top, v x.1 ^ α) =
      ∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ α := by
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.range g)]
    let eRange : Fin g ≃ Finset.range g :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_equiv eRange (fun j : Fin g ↦ fibreOrderStat w π z j.1 ^ α)
      (fun j : Finset.range g ↦ fibreOrderStat w π z j.1 ^ α) fun _ ↦ rfl]
    refine Fintype.sum_of_injective φ hφ_inj _ _ (fun j hj ↦ ?_) (fun x ↦ ?_)
    · have hlt_all : ∀ u : P, weightDescRank v r u < j.1 := by
        intro u
        by_contra! hju
        rcases eq_or_lt_of_le hju with heq | hlt
        · exact hj ⟨⟨u, heq ▸ j.2⟩, Fin.ext heq.symm⟩
        · obtain ⟨y, _, hyj⟩ := exists_weightDescRank_eq_of_lt hfin hr u hlt
          exact hj ⟨⟨y, hyj ▸ j.2⟩, Fin.ext hyj⟩
      rw [(fibreOrderStat_eq_of_rank hw hsum π z hr j.1).2 hlt_all, Real.zero_rpow hα.ne']
    · dsimp only [φ]
      rw [(fibreOrderStat_eq_of_rank hw hsum π z hr (weightDescRank v r x.1)).1 x.1 rfl]
  rw [hF_eq_P, hsplitP, hTop_eq, tsum_excess_fibreOrderStat_eq hw hsum π z hα g r hr]

private lemma fibre_coarse_ineq {W Z : Type*} [Countable W] {g : ℕ}
    {w : W → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (lab : W → Fin g)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hpow : Summable (fun u ↦ w u ^ α)) (z : Z) :
    |2 - 2 ^ α| * (∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0) ≤
      signedPowDefect α
        (∑' u : { u : W // π u = z }, w u.1 ^ α)
        (∑ c : Fin g, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α) := by
  classical
  let F := { u : W // π u = z }
  let P := { u : W // π u = z ∧ 0 < w u }
  have hsumF : Summable (fun u : F ↦ w u.1) := hsum.comp_injective Subtype.coe_injective
  have hpowF : Summable (fun u : F ↦ w u.1 ^ α) := hpow.comp_injective Subtype.coe_injective
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat P
  let classSub : Fin g → Type _ := fun c ↦ { u : F // lab u.1 = c }
  have hclass_max : ∀ c : Fin g, Nonempty (classSub c) →
      ∃ μ : classSub c, ∀ u : classSub c, w u.1.1 ≤ w μ.1.1 :=
    fun c _ ↦ exists_max_of_nonempty (fun u ↦ hw u.1.1)
      (hsumF.comp_injective Subtype.coe_injective)
  let C_ne : Finset (Fin g) := Finset.univ.filter fun c : Fin g ↦ Nonempty (classSub c)
  have hc_ne : ∀ c : C_ne, Nonempty (classSub c.1) :=
    fun c ↦ (Finset.mem_filter.mp (show c.1 ∈ Finset.univ.filter _ from c.2)).2
  obtain ⟨M, hM_card, hM_mem⟩ : ∃ M : Finset F, M.card ≤ g ∧
      ∀ (c : Fin g) (hc : Nonempty (classSub c)), (hclass_max c hc).choose.1 ∈ M :=
    ⟨C_ne.attach.image (fun c ↦ (hclass_max c.1 (hc_ne c)).choose.1),
      Finset.card_image_le.trans (C_ne.card_attach.trans_le
        ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin g))),
      fun c hc ↦ Finset.mem_image.mpr
        ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hclass_bound : ∀ c : Fin g,
      |2 - 2 ^ α| * (∑' u : classSub c,
        if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α) ≤
      signedPowDefect α (∑' u : classSub c, w u.1.1 ^ α)
        ((∑' u : F, if lab u.1 = c then w u.1 else 0) ^ α) := by
    intro c
    have hsum_c : Summable (fun u : classSub c ↦ w u.1.1) :=
      hsumF.comp_injective Subtype.coe_injective
    have hpow_c : Summable (fun u : classSub c ↦ w u.1.1 ^ α) :=
      hpowF.comp_injective Subtype.coe_injective
    have htsum_eq_c : (∑' u : F, if lab u.1 = c then w u.1 else 0) =
        ∑' u : classSub c, w u.1.1 :=
      ((tsum_subtype { u : F | lab u.1 = c } (fun u : F ↦ w u.1)).trans
        (tsum_congr fun u ↦ by simp [Set.indicator_apply])).symm
    rw [htsum_eq_c]
    by_cases hc : Nonempty (classSub c)
    · let μ := (hclass_max c hc).choose
      have hμ_mem : μ.1 ∈ M := hM_mem c hc
      have hcore := (class_defect_le (fun u : classSub c ↦ hw u.1.1) hsum_c hα0 hα1
        hpow_c).2 μ (hclass_max c hc).choose_spec
      have hle_sum : (∑' u : classSub c, if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α) ≤
          ∑' u : { u : classSub c // u ≠ μ }, w u.1.1.1 ^ α := by
        have h1 : (∑' u : classSub c, if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α) =
            ∑' u : { u : classSub c // u ≠ μ },
              if (u.1.1 : F) ∈ M then 0 else w u.1.1.1 ^ α := by
          let g_c : classSub c → ℝ := fun u ↦ if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α
          have hgc : Summable g_c := hpow_c.of_nonneg_of_le
            (fun _ ↦ by
              dsimp [g_c]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw _) α])
            (fun _ ↦ by
              dsimp [g_c]; split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl])
          have hs1 : Summable (fun u : { u : classSub c // u = μ } ↦ g_c u.1) :=
            hgc.comp_injective Subtype.coe_injective
          have hs2 : Summable (fun u : { u : classSub c // u ≠ μ } ↦ g_c u.1) :=
            hgc.comp_injective Subtype.coe_injective
          rw [← Summable.tsum_add_tsum_compl (f := g_c) (s := { u : classSub c | u = μ }) hs1 hs2]
          have h0 : (∑' u : { u : classSub c // u = μ }, g_c u.1) = 0 :=
            (tsum_eq_single (⟨μ, rfl⟩ : { u : classSub c // u = μ })
              fun u hu ↦ False.elim (hu (Subtype.ext u.2))).trans
              (ite_eq_left hμ_mem)
          change (∑' u : { u : classSub c // u = μ }, g_c u.1) +
            (∑' u : { u : classSub c // u ≠ μ }, g_c u.1) = _
          rw [h0, zero_add]
        rw [h1]
        refine Summable.tsum_le_tsum (fun u ↦ ?_) ?_ (hpow_c.comp_injective Subtype.coe_injective)
        · split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl]
        · exact (hpow_c.comp_injective Subtype.coe_injective).of_nonneg_of_le
            (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw _) α])
            (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl])
      exact (mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)).trans hcore
    · have : IsEmpty (classSub c) := not_nonempty_iff.mp hc
      simp [signedPowDefect, Real.zero_rpow hα0.ne']
  have hsum_c_lhs : (∑ c : Fin g, ∑' u : classSub c,
      if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α) =
      ∑' u : F, if u ∈ M then 0 else w u.1 ^ α := by
    let e : (Σ c : Fin g, classSub c) ≃ F := Equiv.sigmaFiberEquiv (fun u : F ↦ lab u.1)
    have hsum_F_notM : Summable (fun u : F ↦ if u ∈ M then 0 else w u.1 ^ α) :=
      hpowF.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw _) α])
        (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl])
    have hsig : Summable (fun p : Σ c : Fin g, classSub c ↦
        if (p.2.1 : F) ∈ M then 0 else w p.2.1.1 ^ α) :=
      e.summable_iff.mpr hsum_F_notM
    have hft : (∑' c : Fin g, ∑' u : classSub c,
        if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α) =
        ∑ c : Fin g, ∑' u : classSub c, if (u.1 : F) ∈ M then 0 else w u.1.1 ^ α :=
      tsum_fintype _
    rw [← hft, ← hsig.tsum_sigma]
    exact e.tsum_eq (fun u : F ↦ if u ∈ M then 0 else w u.1 ^ α)
  have hsum_c_pow : (∑ c : Fin g, ∑' u : classSub c, w u.1.1 ^ α) = ∑' u : F, w u.1 ^ α := by
    let e : (Σ c : Fin g, classSub c) ≃ F := Equiv.sigmaFiberEquiv (fun u : F ↦ lab u.1)
    have hsig : Summable (fun p : Σ c : Fin g, classSub c ↦ w p.2.1.1 ^ α) :=
      e.summable_iff.mpr hpowF
    have hft : (∑' c : Fin g, ∑' u : classSub c, w u.1.1 ^ α) =
        ∑ c : Fin g, ∑' u : classSub c, w u.1.1 ^ α :=
      tsum_fintype _
    rw [← hft, ← hsig.tsum_sigma]
    exact e.tsum_eq (fun u : F ↦ w u.1 ^ α)
  have hsum_classes : |2 - 2 ^ α| * (∑' u : F, if u ∈ M then 0 else w u.1 ^ α) ≤
      signedPowDefect α (∑' u : F, w u.1 ^ α)
        (∑ c : Fin g, (∑' u : F, if lab u.1 = c then w u.1 else 0) ^ α) := by
    have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hclass_bound c
    rw [← Finset.mul_sum, hsum_c_lhs] at hle
    refine hle.trans_eq ?_
    dsimp only [signedPowDefect]
    split_ifs <;> rw [Finset.sum_sub_distrib, hsum_c_pow]
  have hF_split : (∑' u : F, if u ∈ M then 0 else w u.1 ^ α) =
      (∑' u : F, w u.1 ^ α) - ∑ u ∈ M, w u.1 ^ α := by
    have h1 : Summable (fun u : F ↦ if u ∈ M then w u.1 ^ α else 0) :=
      hpowF.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw _) α])
    have h2 : Summable (fun u : F ↦ if u ∈ M then 0 else w u.1 ^ α) :=
      hpowF.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw _) α])
        (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (hw _) α; exact le_rfl])
    have hadd : (∑' u : F, if u ∈ M then w u.1 ^ α else 0) +
        (∑' u : F, if u ∈ M then 0 else w u.1 ^ α) = ∑' u : F, w u.1 ^ α := by
      rw [← h1.tsum_add h2]
      exact tsum_congr fun u ↦ by by_cases hu : u ∈ M <;> simp [hu]
    have hM_fin : (∑' u : F, if u ∈ M then w u.1 ^ α else 0) = ∑ u ∈ M, w u.1 ^ α :=
      (tsum_eq_sum fun u hu ↦ ite_eq_right hu).trans
        (Finset.sum_congr rfl fun u hu ↦ ite_eq_left hu)
    linarith
  have hM_le : ∑ u ∈ M, w u.1 ^ α ≤ ∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ α :=
    sum_finset_rpow_le_sum_range_fibreOrderStat hw hsum π z hα0 M hM_card
  have hF_top := fibre_pow_eq_top_add_excess (g := g) hw hsum π z hα0 hpow r hr
  have hT_le : (∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0) ≤
      ∑' u : F, if u ∈ M then 0 else w u.1 ^ α := by
    linarith
  exact (mul_le_mul_of_nonneg_left hT_le (abs_nonneg _)).trans hsum_classes

private lemma global_coarse_decomposition {W Z : Type*} [Countable W] {g : ℕ}
    {w : W → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (lab : W → Fin g)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hpow : Summable (fun u ↦ w u ^ α)) :
    Summable (fun z : Z ↦ ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0) ∧
    Summable (fun z : Z ↦ signedPowDefect α
      (∑' u : { u : W // π u = z }, w u.1 ^ α)
      (∑ c : Fin g, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α)) ∧
    (∑' z : Z, signedPowDefect α
      (∑' u : { u : W // π u = z }, w u.1 ^ α)
      (∑ c : Fin g, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α)) =
      signedPowDefect α (∑' u, w u ^ α)
        (∑' zc : Z × Fin g, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) := by
  classical
  let F : Z → Type _ := fun z ↦ { u : W // π u = z }
  have hsum_fib_pow : Summable (fun z : Z ↦ ∑' u : F z, w u.1 ^ α) := by
    have hsig : Summable (fun p : Σ z : Z, F z ↦ w p.2.1 ^ α) :=
      (Equiv.sigmaFiberEquiv π).summable_iff.mpr hpow
    exact hsig.sigma
  have htsum_pow_eq : (∑' z : Z, ∑' u : F z, w u.1 ^ α) = ∑' u : W, w u ^ α := by
    have hsig : Summable (fun p : Σ z : Z, F z ↦ w p.2.1 ^ α) :=
      (Equiv.sigmaFiberEquiv π).summable_iff.mpr hpow
    rw [← hsig.tsum_sigma]
    exact (Equiv.sigmaFiberEquiv π).tsum_eq (fun u : W ↦ w u ^ α)
  have hsum_zc := summable_class_sum_rpow hw hsum π lab hα0 hα1 hpow
  have hzc_eq : ∀ (z : Z) (c : Fin g),
      (∑' u : { u : W // π u = z ∧ lab u = c }, w u.1) =
      ∑' u : F z, if lab u.1 = c then w u.1 else 0 := by
    intro z c
    let emb : { u : W // π u = z ∧ lab u = c } → F z := fun u ↦ ⟨u.1, u.2.1⟩
    have hemb : Function.Injective emb := fun u₁ u₂ h ↦ Subtype.ext (Subtype.mk.inj h)
    refine (Function.Injective.tsum_eq (f := fun u : F z ↦ if lab u.1 = c then w u.1 else 0)
      hemb fun u hu ↦ ?_).symm.trans (tsum_congr fun u ↦ ite_eq_left u.2.2) |>.symm
    by_cases hlab : lab u.1 = c
    · exact ⟨⟨u.1, u.2, hlab⟩, Subtype.ext rfl⟩
    · rw [Function.mem_support, ite_eq_right hlab] at hu
      exact False.elim (hu rfl)
  have hsum_fib_lab : Summable (fun z : Z ↦
      ∑ c : Fin g, (∑' u : F z, if lab u.1 = c then w u.1 else 0) ^ α) := by
    have hsig : Summable (fun p : Σ z : Z, Fin g ↦
        (∑' u : { u : W // π u = p.1 ∧ lab u = p.2 }, w u.1) ^ α) :=
      (Equiv.sigmaEquivProd Z (Fin g)).summable_iff.mpr hsum_zc
    refine hsig.sigma.congr fun z ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hzc_eq z c]
  have htsum_lab_eq : (∑' z : Z, ∑ c : Fin g,
      (∑' u : F z, if lab u.1 = c then w u.1 else 0) ^ α) =
      ∑' zc : Z × Fin g, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α := by
    have hsig : Summable (fun p : Σ z : Z, Fin g ↦
        (∑' u : { u : W // π u = p.1 ∧ lab u = p.2 }, w u.1) ^ α) :=
      (Equiv.sigmaEquivProd Z (Fin g)).summable_iff.mpr hsum_zc
    have hcongr : (∑' z : Z, ∑ c : Fin g,
        (∑' u : F z, if lab u.1 = c then w u.1 else 0) ^ α) =
        ∑' z : Z, ∑' c : Fin g,
          (∑' u : { u : W // π u = z ∧ lab u = c }, w u.1) ^ α :=
      tsum_congr fun z ↦ (tsum_fintype _).symm.trans
        (tsum_congr fun c ↦ by rw [hzc_eq z c])
    rw [hcongr, ← hsig.tsum_sigma]
    exact (Equiv.sigmaEquivProd Z (Fin g)).tsum_eq
      (fun zc : Z × Fin g ↦ (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α)
  have hsum_rhs : Summable (fun z : Z ↦ signedPowDefect α
      (∑' u : F z, w u.1 ^ α)
      (∑ c : Fin g, (∑' u : F z, if lab u.1 = c then w u.1 else 0) ^ α)) := by
    dsimp only [signedPowDefect]
    split_ifs
    · exact hsum_fib_pow.sub hsum_fib_lab
    · exact hsum_fib_lab.sub hsum_fib_pow
  have hsum_lhs : Summable (fun z : Z ↦
      ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0) := by
    have hd_pos : (0 : ℝ) < |(2 : ℝ) - (2 : ℝ) ^ α| := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦
      hα1 (by
        have h2 : (2 : ℝ) ^ α = (2 : ℝ) ^ (1 : ℝ) := by simpa using h.symm
        exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h2)))
    have hle : ∀ z : Z, (∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0) ≤
        |(2 : ℝ) - (2 : ℝ) ^ α|⁻¹ * signedPowDefect α (∑' u : F z, w u.1 ^ α)
          (∑ c : Fin g, (∑' u : F z, if lab u.1 = c then w u.1 else 0) ^ α) := fun z ↦ by
      rw [← div_eq_inv_mul, le_div_iff₀' hd_pos]
      exact fibre_coarse_ineq hw hsum π lab hα0 hα1 hpow z
    refine Summable.of_nonneg_of_le (fun z ↦ tsum_nonneg fun j ↦ by
      split_ifs <;> [exact Real.rpow_nonneg (fibreOrderStat_nonneg w π z j) α; exact le_rfl])
      hle (hsum_rhs.const_smul |(2 : ℝ) - (2 : ℝ) ^ α|⁻¹)
  refine ⟨hsum_lhs, hsum_rhs, ?_⟩
  dsimp only [signedPowDefect]
  split_ifs
  · rw [hsum_fib_pow.tsum_sub hsum_fib_lab, htsum_pow_eq, htsum_lab_eq]
  · rw [hsum_fib_lab.tsum_sub hsum_fib_pow, htsum_pow_eq, htsum_lab_eq]

/-- Sharp coarsening inequality with `g` auxiliary labels for nonnegative summable weights. -/
theorem coarse_ineq_of_nonneg {W Z : Type*} [Countable W] (w : W → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) {g : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hpow : Summable (fun u ↦ w u ^ α)) (lab : W → Fin g) :
    |(2 : ℝ) - (2 : ℝ) ^ α| * excessFibrePowerSum w π α g ≤
      |∑' u, w u ^ α -
        ∑' zc : Z × Fin g, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α| := by
  obtain ⟨hsum_lhs, hsum_rhs, htsum_eq⟩ :=
    global_coarse_decomposition hw hsum π lab hα0 hα1 hpow
  have hle_sum : |(2 : ℝ) - (2 : ℝ) ^ α| * excessFibrePowerSum w π α g ≤
      signedPowDefect α (∑' u, w u ^ α)
        (∑' zc : Z × Fin g, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) := by
    rw [excessFibrePowerSum_def, ← tsum_mul_left, ← htsum_eq]
    exact (hsum_lhs.const_smul |(2 : ℝ) - (2 : ℝ) ^ α|).tsum_le_tsum
      (fun z ↦ fibre_coarse_ineq hw hsum π lab hα0 hα1 hpow z) hsum_rhs
  refine hle_sum.trans ?_
  dsimp only [signedPowDefect]
  split_ifs
  · exact le_abs_self _
  · rw [abs_sub_comm]; exact le_abs_self _

/-- Sharp coarsening inequality with `g` auxiliary labels for positive summable weights. -/
theorem coarse_ineq {W Z : Type*} [Countable W] (w : W → ℝ) (hw : ∀ u, 0 < w u)
    (hsum : Summable w) (π : W → Z) {g : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hpow : Summable (fun u ↦ w u ^ α)) (lab : W → Fin g) :
    |(2 : ℝ) - (2 : ℝ) ^ α| * excessFibrePowerSum w π α g ≤
      |∑' u, w u ^ α -
        ∑' zc : Z × Fin g, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α| :=
  coarse_ineq_of_nonneg w (fun u ↦ (hw u).le) hsum π hα0 hα1 hpow lab

private lemma weightDescRank_equiv {F P : Type*} (e : F ≃ P) (v : P → ℝ) (r : P → ℕ) (x : F) :
    weightDescRank (fun u : F ↦ v (e u)) (fun u : F ↦ r (e u)) x = weightDescRank v r (e x) := by
  rw [weightDescRank_def, weightDescRank_def]
  have hcard : Nat.card { y : F // weightDescLt (fun u ↦ v (e u)) (fun u ↦ r (e u)) y x } =
      Nat.card { y : P // weightDescLt v r y (e x) } := by
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨e y.1, by
          have hy := y.2; rw [weightDescLt_def] at hy ⊢; exact hy⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          have hy := y.2; rw [weightDescLt_def] at hy ⊢; simpa using hy⟩
        left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  exact hcard

/-- Equality characterization for `g = 1` and positive weights: equality holds in `coarse_ineq`
if and only if every fibre of `π` is either a subsingleton or a `2`-element fibre of constant
weight. -/
theorem coarse_eq_iff_of_one {W Z : Type*} [Countable W] (w : W → ℝ) (hw : ∀ u, 0 < w u)
    (hsum : Summable w) (π : W → Z) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hpow : Summable (fun u ↦ w u ^ α)) (lab : W → Fin 1) :
    |∑' u, w u ^ α -
        ∑' zc : Z × Fin 1, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α| =
      |(2 : ℝ) - (2 : ℝ) ^ α| * excessFibrePowerSum w π α 1 ↔
    ∀ z : Z, Subsingleton { u : W // π u = z } ∨
      (Nat.card { u : W // π u = z } = 2 ∧
        ∀ u v : { u : W // π u = z }, w u.1 = w v.1) := by
  have hw0 : ∀ u, 0 ≤ w u := fun u ↦ (hw u).le
  obtain ⟨hsum_lhs, hsum_rhs, htsum_eq⟩ :=
    global_coarse_decomposition hw0 hsum π lab hα0 hα1 hpow
  have hnonneg_global : 0 ≤ signedPowDefect α (∑' u, w u ^ α)
      (∑' zc : Z × Fin 1, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) :=
    (mul_nonneg (abs_nonneg _) (excessFibrePowerSum_nonneg w π α 1)).trans
      (by
        rw [excessFibrePowerSum_def, ← tsum_mul_left, ← htsum_eq]
        exact (hsum_lhs.const_smul |(2 : ℝ) - (2 : ℝ) ^ α|).tsum_le_tsum
          (fun z ↦ fibre_coarse_ineq hw0 hsum π lab hα0 hα1 hpow z) hsum_rhs)
  have habs_eq : |∑' u, w u ^ α -
      ∑' zc : Z × Fin 1, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α| =
      signedPowDefect α (∑' u, w u ^ α)
        (∑' zc : Z × Fin 1, (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) := by
    dsimp only [signedPowDefect] at hnonneg_global ⊢
    split_ifs at hnonneg_global ⊢
    · exact abs_of_nonneg hnonneg_global
    · rw [abs_sub_comm]; exact abs_of_nonneg hnonneg_global
  rw [habs_eq, ← htsum_eq, excessFibrePowerSum_def, ← tsum_mul_left, eq_comm]
  have hsum_mul : Summable (fun z : Z ↦
      |(2 : ℝ) - (2 : ℝ) ^ α| * ∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) :=
    hsum_lhs.const_smul |(2 : ℝ) - (2 : ℝ) ^ α|
  have hle_pt : ∀ z : Z,
      |(2 : ℝ) - (2 : ℝ) ^ α| * (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) ≤
      signedPowDefect α (∑' u : { u : W // π u = z }, w u.1 ^ α)
        (∑ c : Fin 1, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α) :=
    fun z ↦ fibre_coarse_ineq hw0 hsum π lab hα0 hα1 hpow z
  have htsum_iff : (∑' z : Z,
        |(2 : ℝ) - (2 : ℝ) ^ α| * ∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) =
      (∑' z : Z, signedPowDefect α (∑' u : { u : W // π u = z }, w u.1 ^ α)
        (∑ c : Fin 1, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α)) ↔
      ∀ z : Z,
        |(2 : ℝ) - (2 : ℝ) ^ α| * (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) =
        signedPowDefect α (∑' u : { u : W // π u = z }, w u.1 ^ α)
          (∑ c : Fin 1, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α) := by
    refine ⟨fun h z ↦ ?_, fun h ↦ tsum_congr h⟩
    have hdiff_sum : Summable (fun z : Z ↦
        signedPowDefect α (∑' u : { u : W // π u = z }, w u.1 ^ α)
          (∑ c : Fin 1, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α) -
        |(2 : ℝ) - (2 : ℝ) ^ α| * (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0)) :=
      hsum_rhs.sub hsum_mul
    have hdiff_zero : (∑' z' : Z,
        (signedPowDefect α (∑' u : { u : W // π u = z' }, w u.1 ^ α)
          (∑ c : Fin 1, (∑' u : { u : W // π u = z' }, if lab u.1 = c then w u.1 else 0) ^ α) -
        |(2 : ℝ) - (2 : ℝ) ^ α| *
          (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z' j ^ α else 0))) =
        0 := by
      rw [hsum_rhs.tsum_sub hsum_mul, h, sub_self]
    have hpt0 : signedPowDefect α (∑' u : { u : W // π u = z }, w u.1 ^ α)
          (∑ c : Fin 1, (∑' u : { u : W // π u = z }, if lab u.1 = c then w u.1 else 0) ^ α) -
        |(2 : ℝ) - (2 : ℝ) ^ α| * (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) =
        0 :=
      le_antisymm
        ((hdiff_sum.le_tsum z fun z' _ ↦ sub_nonneg.mpr (hle_pt z')).trans_eq hdiff_zero)
        (sub_nonneg.mpr (hle_pt z))
    exact (sub_eq_zero.mp hpt0).symm
  rw [htsum_iff]
  refine forall_congr' fun z ↦ ?_
  let F := { u : W // π u = z }
  have hsumF : Summable (fun u : F ↦ w u.1) := hsum.comp_injective Subtype.coe_injective
  have hpowF : Summable (fun u : F ↦ w u.1 ^ α) := hpow.comp_injective Subtype.coe_injective
  have hfin1_eq : (∑ c : Fin 1, (∑' u : F, if lab u.1 = c then w u.1 else 0) ^ α) =
      (∑' u : F, w u.1) ^ α := by
    rw [Fintype.sum_unique]
    congr 1
    exact tsum_congr fun u ↦ ite_eq_left (Subsingleton.elim (lab u.1) default)
  rw [hfin1_eq, eq_comm]
  by_cases hne : Nonempty F
  · let P := { u : W // π u = z ∧ 0 < w u }
    let ePF : F ≃ P :=
      { toFun := fun u ↦ ⟨u.1, u.2, hw u.1⟩
        invFun := fun u ↦ ⟨u.1, u.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨rP, hrP⟩ := Countable.exists_injective_nat P
    let rF : F → ℕ := fun u ↦ rP (ePF u)
    have hsumP : Summable (fun u : P ↦ w u.1) := hsum.comp_injective Subtype.coe_injective
    have hfinP : ∀ x : P, { y : P | w x.1 ≤ w y.1 }.Finite :=
      fun x ↦ finite_const_le_of_summable (fun y : P ↦ (hw y.1).le) hsumP x.2.2
    have hrk_eq : ∀ u : F,
        weightDescRank (fun y : F ↦ w y.1) rF u =
          weightDescRank (fun y : P ↦ w y.1) rP (ePF u) :=
      fun u ↦ weightDescRank_equiv ePF (fun y : P ↦ w y.1) rP u
    obtain ⟨x₀⟩ := hne
    obtain ⟨μ, hμ_rk⟩ : ∃ μ : F, weightDescRank (fun u : F ↦ w u.1) rF μ = 0 := by
      by_cases h0 : weightDescRank (fun u : F ↦ w u.1) rF x₀ = 0
      · exact ⟨x₀, h0⟩
      · obtain ⟨yP, _, hyP⟩ := exists_weightDescRank_eq_of_lt hfinP hrP (ePF x₀)
          (by rw [← hrk_eq x₀]; exact Nat.pos_of_ne_zero h0)
        refine ⟨ePF.symm yP, ?_⟩
        rw [hrk_eq, Equiv.apply_symm_apply, hyP]
    have hμ_rkP : weightDescRank (fun y : P ↦ w y.1) rP (ePF μ) = 0 := by
      rw [← hrk_eq μ, hμ_rk]
    have hμ_max : ∀ u : F, w u.1 ≤ w μ.1 := by
      intro u
      by_contra! hlt
      have hlt' : weightDescLt (fun y : P ↦ w y.1) rP (ePF u) (ePF μ) := Or.inl hlt
      have hrk_lt : weightDescRank (fun y : P ↦ w y.1) rP (ePF u) <
          weightDescRank (fun y : P ↦ w y.1) rP (ePF μ) :=
        weightDescRank_strictMono hfinP rP hlt'
      omega
    have hexcess_eq : (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) =
        ∑' u : { u : F // u ≠ μ }, w u.1.1 ^ α := by
      rw [← tsum_excess_fibreOrderStat_eq hw0 hsum π z hα0 1 rP hrP]
      let eSub : { u : P // 1 ≤ weightDescRank (fun y : P ↦ w y.1) rP u } ≃
          { u : F // u ≠ μ } :=
        { toFun := fun u ↦ ⟨ePF.symm u.1, fun heq ↦ by
            have h1 := u.2
            have hu_eq : u.1 = ePF μ := by rw [← heq, Equiv.apply_symm_apply]
            rw [hu_eq, hμ_rkP] at h1
            omega⟩
          invFun := fun u ↦ ⟨ePF u.1, by
            have hne_rk : weightDescRank (fun y : P ↦ w y.1) rP (ePF u.1) ≠ 0 := by
              intro h0
              exact u.2 (ePF.injective
                (weightDescRank_injective hfinP hrP (h0.trans hμ_rkP.symm)))
            exact Nat.pos_of_ne_zero hne_rk⟩
          left_inv := fun u ↦ Subtype.ext (Equiv.apply_symm_apply ePF u.1)
          right_inv := fun u ↦ Subtype.ext (Equiv.symm_apply_apply ePF u.1) }
      exact eSub.tsum_eq (fun u ↦ w u.1.1 ^ α)
    rw [hexcess_eq]
    exact class_defect_eq_iff_of_pos (fun u : F ↦ hw u.1) hsumF hα0 hα1 hpowF μ hμ_max
  · have hEmpty : IsEmpty F := not_nonempty_iff.mp hne
    have hsub : Subsingleton F := inferInstance
    have hstat0 : ∀ j : ℕ, fibreOrderStat w π z j = 0 := fun j ↦
      le_antisymm (by
        rw [fibreOrderStat_def]
        exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩
          ⟨le_rfl, ∅, Nat.zero_le j, fun u _ ↦ hEmpty.elim u⟩)
        (fibreOrderStat_nonneg w π z j)
    have hlhs0 : signedPowDefect α (∑' u : F, w u.1 ^ α) ((∑' u : F, w u.1) ^ α) = 0 := by
      simp [signedPowDefect, Real.zero_rpow hα0.ne']
    have hrhs0 : |(2 : ℝ) - (2 : ℝ) ^ α| *
        (∑' j : ℕ, if 1 ≤ j then fibreOrderStat w π z j ^ α else 0) = 0 := by
      simp [hstat0, Real.zero_rpow hα0.ne']
    rw [hlhs0, hrhs0]
    exact ⟨fun _ ↦ Or.inl hsub, fun _ ↦ rfl⟩

private lemma fin_card_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun u : Fin N ↦ u.val < k)).card = k := by
  have hbij : Finset.univ.filter (fun u : Fin N ↦ u.val < k) =
      (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hu ↦ ⟨⟨u.val, hu⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma fibreOrderStat_unit_of_antitone {N : ℕ} {w : Fin N → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hanti : Antitone w) (j : ℕ) :
    fibreOrderStat w (fun _ ↦ ()) () j = if h : j < N then w ⟨j, h⟩ else 0 := by
  classical
  let π : Fin N → Unit := fun _ ↦ ()
  split_ifs with hj
  · let u₀ : Fin N := ⟨j, hj⟩
    let s : Finset { u : Fin N // π u = () } :=
      (Finset.univ.filter (fun u : Fin N ↦ u.val < j)).map
        ⟨fun u ↦ ⟨u, rfl⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
    have hs_card : s.card ≤ j := by
      rw [Finset.card_map, fin_card_filter_lt hj.le]
    have hs_ub : ∀ u ∉ s, w u.1 ≤ w u₀ := by
      intro u hu
      have hnot : ¬ u.1.val < j := fun hlt ↦ hu (Finset.mem_map.mpr
        ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Subtype.ext rfl⟩)
      exact hanti (Fin.mk_le_mk.mpr (not_lt.mp hnot))
    have hle : fibreOrderStat w π () j ≤ w u₀ := by
      rw [fibreOrderStat_def]
      exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨hw u₀, s, hs_card, hs_ub⟩
    have hge : w u₀ ≤ fibreOrderStat w π () j := by
      rw [fibreOrderStat_def]
      have hne : { m : ℝ | 0 ≤ m ∧
          ∃ s : Finset { u : Fin N // π u = () }, s.card ≤ j ∧ ∀ u ∉ s, w u.1 ≤ m }.Nonempty :=
        ⟨w u₀, hw u₀, s, hs_card, hs_ub⟩
      refine le_csInf hne fun m ⟨_, s', hs'card, hs'ub⟩ ↦ ?_
      let T : Finset { u : Fin N // π u = () } :=
        (Finset.univ.filter (fun u : Fin N ↦ u.val < j + 1)).map
          ⟨fun u ↦ ⟨u, rfl⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
      have hT_card : s'.card < T.card := by
        rw [Finset.card_map, fin_card_filter_lt hj]
        exact Nat.lt_succ_of_le hs'card
      obtain ⟨u, huT, hus'⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp huT
      have hle_j : u'.val ≤ j := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hu').2
      exact (hanti (Fin.mk_le_mk.mpr hle_j)).trans (hs'ub ⟨u', rfl⟩ hus')
    exact le_antisymm hle hge
  · refine le_antisymm ?_ (fibreOrderStat_nonneg w π () j)
    let s : Finset { u : Fin N // π u = () } := Finset.univ
    have hs_card : s.card ≤ j := by
      have hcard : s.card = N := by
        rw [Finset.card_univ]
        exact (Fintype.card_of_bijective
          (f := fun u : Fin N ↦ (⟨u, rfl⟩ : { u : Fin N // π u = () }))
          ⟨fun _ _ h ↦ Subtype.mk.inj h, fun ⟨u, _⟩ ↦ ⟨u, Subtype.ext rfl⟩⟩).symm.trans
          (Fintype.card_fin N)
      rw [hcard]
      exact not_lt.mp hj
    rw [fibreOrderStat_def]
    exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨le_rfl, s, hs_card, fun u hu ↦
      False.elim (hu (Finset.mem_univ u))⟩

/-- Sharpness of the universal constant `|2 - 2 ^ α|` in `coarse_ineq` for every `1 ≤ g` and
`0 < α`. -/
theorem coarse_optimal {g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) :
    ∃ (W : Type) (_ : Fintype W) (w : W → ℝ) (_ : ∀ u, 0 < w u) (_ : ∑ u, w u = 1)
      (π : W → Unit), 0 < excessFibrePowerSum w π α g ∧
      ∃ lab : W → Fin g,
        |∑ u, w u ^ α - ∑ c : Fin g, (∑ u, if lab u = c then w u else 0) ^ α| =
          |(2 : ℝ) - (2 : ℝ) ^ α| * excessFibrePowerSum w π α g := by
  let S : ℝ := (g : ℝ) - 1 / 2
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hS_pos : 0 < S := by dsimp [S]; linarith
  let w : Fin (g + 1) → ℝ := fun u ↦ (if u.val < g - 1 then (1 : ℝ) else 1 / 4) / S
  have hw_pos : ∀ u : Fin (g + 1), 0 < w u := fun u ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hw_sum : ∑ u : Fin (g + 1), w u = 1 := by
    have hpt : ∀ u : Fin (g + 1),
        (if u.val < g - 1 then (1 : ℝ) else 1 / 4) =
        (1 / 4 : ℝ) + (if u.val < g - 1 then 3 / 4 else 0) := fun u ↦ by
      split_ifs <;> norm_num
    rw [← Finset.sum_div]
    have hnum : (∑ u : Fin (g + 1), if u.val < g - 1 then (1 : ℝ) else 1 / 4) = S := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hfilt : (∑ u : Fin (g + 1), if u.val < g - 1 then (3 / 4 : ℝ) else 0) =
          ((g - 1 : ℕ) : ℝ) * (3 / 4) := by
        have hite : ∀ u : Fin (g + 1), (if u.val < g - 1 then (3 / 4 : ℝ) else 0) =
            if u ∈ Finset.univ.filter (fun x : Fin (g + 1) ↦ x.val < g - 1)
            then 3 / 4 else 0 := fun u ↦ by simp
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          fin_card_filter_lt (by omega : g - 1 ≤ g + 1), nsmul_eq_mul]
      rw [hfilt]
      have hg_sub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
        rw [Nat.cast_sub hg, Nat.cast_one]
      rw [hg_sub]; push_cast; dsimp [S]; ring
    rw [hnum, div_self hS_pos.ne']
  let π : Fin (g + 1) → Unit := fun _ ↦ ()
  have hw_anti : Antitone w := by
    intro u v huv
    dsimp only [w]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    have huv_val : u.val ≤ v.val := huv
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_le_of_lt huv_val h1))
    · norm_num
    · exact le_rfl
  let η : ℝ := (1 / 4 : ℝ) / S
  have hη_pos : 0 < η := by positivity
  have hexcess : excessFibrePowerSum w π α g = η ^ α := by
    rw [excessFibrePowerSum_def, tsum_fintype, Fintype.sum_unique]
    have hpt : ∀ j : ℕ, (if g ≤ j then fibreOrderStat w π () j ^ α else 0) =
        if j = g then η ^ α else 0 := fun j ↦ by
      rw [fibreOrderStat_unit_of_antitone (fun u ↦ (hw_pos u).le) hw_anti j]
      by_cases hj : j = g
      · rw [hj, ite_eq_left le_rfl, ite_eq_left rfl, dite_eq_left (Nat.lt_succ_self g)]
        dsimp only [w, η]
        rw [ite_eq_right (by omega : ¬ g < g - 1)]
      · rw [ite_eq_right hj]
        by_cases hgj : g ≤ j
        · rw [ite_eq_left hgj]
          have hnot : ¬ j < g + 1 := by omega
          rw [dite_eq_right hnot, Real.zero_rpow hα0.ne']
        · exact ite_eq_right hgj
    simp_rw [hpt]
    exact (tsum_eq_single g fun j hj ↦ ite_eq_right hj).trans (ite_eq_left rfl)
  have hexcess_pos : 0 < excessFibrePowerSum w π α g := by
    rw [hexcess]; exact Real.rpow_pos_of_pos hη_pos α
  let lab : Fin (g + 1) → Fin g := fun u ↦ ⟨min u.val (g - 1), by omega⟩
  refine ⟨Fin (g + 1), inferInstance, w, hw_pos, hw_sum, π, hexcess_pos, lab, ?_⟩
  let c₀ : Fin g := ⟨g - 1, by omega⟩
  have hclass_ne : ∀ c : Fin g, c ≠ c₀ →
      (∑ u : Fin (g + 1), if lab u = c then w u else 0) ^ α =
      w ⟨c.val, by omega⟩ ^ α := by
    intro c hc
    have hcv : c.val < g - 1 := by
      have hne_val : c.val ≠ g - 1 := fun h ↦ hc (Fin.ext h)
      omega
    have hsingle : ∀ u : Fin (g + 1),
        (if lab u = c then w u else 0) = if u = ⟨c.val, by omega⟩ then w u else 0 := fun u ↦ by
      by_cases hu : u = ⟨c.val, by omega⟩
      · subst hu; simp [lab, min_eq_left hcv.le]
      · rw [ite_eq_right hu, ite_eq_right]
        intro hlab
        have hmin : min u.val (g - 1) = c.val := Fin.mk.inj hlab
        have huv : u.val = c.val := by omega
        exact hu (Fin.ext huv)
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hclass_c₀ : (∑ u : Fin (g + 1), if lab u = c₀ then w u else 0) ^ α =
      2 ^ α * η ^ α := by
    let u₁ : Fin (g + 1) := ⟨g - 1, by omega⟩
    let u₂ : Fin (g + 1) := ⟨g, Nat.lt_succ_self g⟩
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
    have hsplit : ∀ u : Fin (g + 1), (if lab u = c₀ then w u else 0) =
        (if u = u₁ then η else 0) + (if u = u₂ then η else 0) := fun u ↦ by
      have hwu₁ : w u₁ = η := by simp [w, u₁, η]
      have hwu₂ : w u₂ = η := by simp [w, u₂, η, show ¬ g < g - 1 by omega]
      by_cases h1 : u = u₁
      · subst h1; simp [lab, c₀, u₁, u₂, hu₁₂, hwu₁]
      · by_cases h2 : u = u₂
        · subst h2
          simp [lab, c₀, u₁, u₂, hu₁₂.symm, hwu₂]
        · have huv1 : u.val ≠ g - 1 := fun h ↦ h1 (Fin.ext h)
          have huv2 : u.val ≠ g := fun h ↦ h2 (Fin.ext h)
          have hnot : lab u ≠ c₀ := fun h ↦ by
            have hmin : min u.val (g - 1) = g - 1 := Fin.mk.inj h
            omega
          simp [h1, h2, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← two_mul, Real.mul_rpow zero_le_two hη_pos.le]
  have hsum_w_pow : ∑ u : Fin (g + 1), w u ^ α =
      (∑ c ∈ Finset.univ.erase c₀, w ⟨c.val, by omega⟩ ^ α) + 2 * η ^ α := by
    let u₁ : Fin (g + 1) := ⟨g - 1, by omega⟩
    let u₂ : Fin (g + 1) := ⟨g, Nat.lt_succ_self g⟩
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
    have hwu₁ : w u₁ = η := by simp [w, u₁, η]
    have hwu₂ : w u₂ = η := by simp [w, u₂, η, show ¬ g < g - 1 by omega]
    have h1 : u₁ ∈ (Finset.univ : Finset (Fin (g + 1))) := Finset.mem_univ u₁
    have h2 : u₂ ∈ (Finset.univ : Finset (Fin (g + 1))).erase u₁ :=
      Finset.mem_erase.mpr ⟨hu₁₂.symm, Finset.mem_univ u₂⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, hwu₁, hwu₂]
    have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin (g + 1))).erase u₁).erase u₂, w x ^ α =
        ∑ c ∈ Finset.univ.erase c₀, w ⟨c.val, by omega⟩ ^ α := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x.val, by
        have hx' := Finset.mem_erase.mp hx
        have hx1 := Finset.mem_erase.mp hx'.2
        have hxn1 : x.val ≠ g - 1 := fun h ↦ hx1.1 (Fin.ext h)
        have hxn2 : x.val ≠ g := fun h ↦ hx'.1 (Fin.ext h)
        omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hx1 := Finset.mem_erase.mp hx'.2
        have hxn1 : x.val ≠ g - 1 := fun h ↦ hx1.1 (Fin.ext h)
        exact Finset.mem_erase.mpr ⟨fun h ↦ hxn1 (Fin.mk.inj h), Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro c hc
        have hc' := Finset.mem_erase.mp hc
        have hcn : c.val ≠ g - 1 := fun h ↦ hc'.1 (Fin.ext h)
        refine ⟨⟨c.val, by omega⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.mk.inj h; omega,
          Finset.mem_erase.mpr ⟨fun h ↦ hcn (Fin.mk.inj h), Finset.mem_univ _⟩⟩
    rw [hrest]; ring
  have hsum_lab_pow : (∑ c : Fin g, (∑ u : Fin (g + 1), if lab u = c then w u else 0) ^ α) =
      (∑ c ∈ Finset.univ.erase c₀, w ⟨c.val, by omega⟩ ^ α) + 2 ^ α * η ^ α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), hclass_c₀,
      Finset.sum_congr rfl fun c hc ↦ hclass_ne c (Finset.mem_erase.mp hc).1, add_comm]
  rw [hsum_w_pow, hsum_lab_pow, hexcess]
  have hdiff : ((∑ c ∈ Finset.univ.erase c₀, w ⟨c.val, by omega⟩ ^ α) + 2 * η ^ α) -
      ((∑ c ∈ Finset.univ.erase c₀, w ⟨c.val, by omega⟩ ^ α) + 2 ^ α * η ^ α) =
      ((2 : ℝ) - (2 : ℝ) ^ α) * η ^ α := by ring
  rw [hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos α)]

/-- No constant strictly greater than `|2 - 2 ^ α|` satisfies the coarsening inequality
in general. -/
theorem coarse_optimal_const {g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α)
    {K : ℝ} (hK : ∀ (W : Type) [Countable W] (w : W → ℝ) (_ : ∀ u, 0 < w u)
      (_ : Summable w) (π : W → Unit) (_ : Summable (fun u ↦ w u ^ α)) (lab : W → Fin g),
      K * excessFibrePowerSum w π α g ≤
        |∑' u, w u ^ α -
          ∑' zc : Unit × Fin g,
            (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α|) :
    K ≤ |(2 : ℝ) - (2 : ℝ) ^ α| := by
  obtain ⟨W, _, w, hw_pos, _, π, hexcess_pos, lab, heq⟩ :=
    coarse_optimal hg hα0
  have hineq := hK W w hw_pos (hasSum_fintype w).summable π
    (hasSum_fintype fun u ↦ w u ^ α).summable lab
  have htsum_w : (∑' u, w u ^ α) = ∑ u, w u ^ α := tsum_fintype _
  have htsum_zc : (∑' zc : Unit × Fin g,
      (∑' u : { u : W // π u = zc.1 ∧ lab u = zc.2 }, w u.1) ^ α) =
      ∑ c : Fin g, (∑ u, if lab u = c then w u else 0) ^ α := by
    rw [tsum_fintype]
    refine Fintype.sum_equiv (Equiv.punitProd (Fin g)) _ _ fun zc ↦ ?_
    rcases zc with ⟨⟨⟩, c⟩
    dsimp only [Equiv.punitProd_apply]
    congr 1
    classical
    exact (tsum_subtype { u : W | π u = () ∧ lab u = c } w).trans
      ((tsum_fintype _).trans (Finset.sum_congr rfl fun u _ ↦ by
        simp [Set.indicator_apply, Subsingleton.elim (π u) ()]))
  rw [htsum_w, htsum_zc, heq] at hineq
  exact (mul_le_mul_iff_left₀ hexcess_pos).mp hineq

end CoarseningInequality

/-! ### Power-Sum Loss Functional -/

section PowerSumLoss

/-- The $g$-list $\alpha$-power-sum loss $\mathcal{L}_{\alpha,g}(f)$ of a map $f$ on $h$-multisets
under `p : PMF G`. -/
noncomputable def powerSumLoss (g : ℕ) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z)
    (p : PMF G) : ℝ :=
  sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
    r = |realRenyiMoment α (multisetLaw p h) -
      realRenyiMoment α ((multisetLaw p h).map (fun u ↦ (f u, χ u)))| }

/-- Definitional unfolding of `powerSumLoss`. -/
theorem powerSumLoss_def (g : ℕ) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (p : PMF G) :
    powerSumLoss g α f p = sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
      r = |realRenyiMoment α (multisetLaw p h) -
        realRenyiMoment α ((multisetLaw p h).map (fun u ↦ (f u, χ u)))| } := rfl

/-- Nonnegativity of `powerSumLoss`. -/
theorem powerSumLoss_nonneg (g : ℕ) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z)
    (p : PMF G) : 0 ≤ powerSumLoss g α f p := by
  rw [powerSumLoss_def]
  exact Real.sInf_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Upper bound on `powerSumLoss` by any single $g$-labelling `χ`. -/
theorem powerSumLoss_le {g : ℕ} (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (p : PMF G)
    (χ : Sym G h → Fin g) :
    powerSumLoss g α f p ≤
      |realRenyiMoment α (multisetLaw p h) -
        realRenyiMoment α ((multisetLaw p h).map (fun u ↦ (f u, χ u)))| := by
  rw [powerSumLoss_def]
  exact csInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _⟩ ⟨χ, rfl⟩

/-- Lower bound on `powerSumLoss` from a uniform lower bound over all $g$-labellings `χ`. -/
theorem le_powerSumLoss {g : ℕ} (hg : 1 ≤ g) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z)
    (p : PMF G) {c : ℝ}
    (hc : ∀ χ : Sym G h → Fin g,
      c ≤ |realRenyiMoment α (multisetLaw p h) -
        realRenyiMoment α ((multisetLaw p h).map (fun u ↦ (f u, χ u)))|) :
    c ≤ powerSumLoss g α f p := by
  rw [powerSumLoss_def]
  exact le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun _ ⟨χ, hr⟩ ↦ hr ▸ hc χ

end PowerSumLoss

end Papers.arxiv_2609_23922
end
