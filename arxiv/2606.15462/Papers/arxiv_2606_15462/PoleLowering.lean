module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.CuspExpansion
public import Papers.arxiv_2606_15462.CuspForms
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.HeckeOperators

import Papers.arxiv_2606_15462.CuspLaurent
import Papers.arxiv_2606_15462.FrickeIdentities

/-!
# Pole-Lowering Expansion on `M₅^!(Γ₀(3), χ₃)`

This module establishes the pole-lowering expansion (`prop:polelowering`, Section 4):

1. Every `f ∈ M₅^!(Γ₀(3), χ₃)` holomorphic at the cusp `0` with pole order `≤ N` at `∞`
   admits an expansion `f = β t C + ∑_{j=0}^N α_j C / t^j` (`poleLoweringExpansion`).
2. If the `q`-expansion of `f` at `∞` lies in `ℤ_{(p)}((q))`, then the expansion coefficients
   `β, α_0, …, α_N` lie in `ℤ_{(p)}` (`poleLoweringExpansion_pAdic`).

## Main results

* `Papers.«arxiv-2606.15462».poleLoweringExpansion`: pole-lowering expansion over `ℂ`.
* `Papers.«arxiv-2606.15462».poleLoweringExpansion_pAdic`: `ℤ_{(p)}`-integrality of the
  pole-lowering coefficients.

## Source correspondence

* Section 4, Proposition 4.3 (`prop:polelowering`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Coefficient Identities for `t C` and `C / t^j` -/

private theorem coeff_tLaurent_mul_cLaurent_of_le_zero (R : Type*) [Field R] {n : ℤ}
    (hn : n ≤ 0) :
    (tLaurent R * cLaurent R).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ≤ 0
  · rw [coeff_tLaurent_of_le_zero R hx1, zero_mul]
  · rw [coeff_cLaurent_of_lt_zero R (by omega), mul_zero]

private theorem coeff_tLaurent_mul_cLaurent_one (R : Type*) [Field R] :
    (tLaurent R * cLaurent R).coeff 1 = 1 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (1, 0)]
  · rw [coeff_tLaurent_one R, coeff_cLaurent_zero R, mul_one]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 ≤ 0
    · rw [coeff_tLaurent_of_le_zero R hx1, zero_mul]
    · have hx1_gt : 1 < x.1 := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_cLaurent_of_lt_zero R (by omega), mul_zero]
  · intro hnot
    have ht1 : (1 : ℤ) ∈ (tLaurent R).support := by
      rw [HahnSeries.mem_support, coeff_tLaurent_one R]
      exact one_ne_zero
    have hc0 : (0 : ℤ) ∈ (cLaurent R).support := by
      rw [HahnSeries.mem_support, coeff_cLaurent_zero R]
      exact one_ne_zero
    exact absurd (Finset.mem_antidiagonal.mpr ⟨ht1, hc0, add_zero 1⟩) hnot

private theorem isPAdicLaurent_cLaurent_div_tLaurent_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    IsPAdicLaurent p (cLaurent ℚ / tLaurent ℚ ^ j) := by
  rw [isPAdicLaurent_def]
  intro n
  obtain ⟨m, hm⟩ := coeff_cLaurent_div_tLaurent_pow_isInt j n
  rw [hm]
  exact isPAdicRat_intCast hp m

/-! ### 2. Linear Combinations in `M₅^!(Γ₀(3), χ₃)` and Complex Pole Lowering -/

private noncomputable def subScaledForm
    (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) (a : ℂ) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := fun τ ↦ f τ - a * g τ
  mdifferentiable' := f.mdifferentiable'.sub (mdifferentiable_const.mul g.mdifferentiable')
  slash_gamma0' := fun γ hγ ↦ by
    ext τ
    have h1 : (fun z ↦ f z - a * g z) = (f : ℍ → ℂ) - a • (g : ℍ → ℂ) := by
      ext z; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, detSlash_sub_apply, detSlash_smul_apply,
      congrFun (f.slash_gamma0' γ hγ) τ, congrFun (g.slash_gamma0' γ hγ) τ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  qExpansionInfty := f.qExpansionInfty - a • g.qExpansionInfty
  hasSum_infty' :=
    (hasLaurentExpansion_def _ _).mp
      (hasLaurentExpansion_sub ((hasLaurentExpansion_def _ _).mpr f.hasSum_infty')
        (hasLaurentExpansion_smul a ((hasLaurentExpansion_def _ _).mpr g.hasSum_infty')))
  qExpansionZero := f.qExpansionZero - a • g.qExpansionZero
  hasSum_zero' := by
    have hfw : frickeW3 5 (fun τ ↦ f τ - a * g τ) =
        fun τ ↦ frickeW3 5 f τ - a * frickeW3 5 g τ := by
      ext τ
      have h1 : (fun z ↦ f z - a * g z) = (f : ℍ → ℂ) - a • (g : ℍ → ℂ) := by
        ext z; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [frickeW3_def, h1, detSlash_sub_apply, detSlash_smul_apply,
        ← frickeW3_def, ← frickeW3_def]
    have h := hasLaurentExpansion_sub ((hasLaurentExpansion_def _ _).mpr f.hasSum_zero')
      (hasLaurentExpansion_smul a ((hasLaurentExpansion_def _ _).mpr g.hasSum_zero'))
    rw [← hfw] at h
    exact (hasLaurentExpansion_def _ _).mp h

private theorem subScaledForm_isHolomorphicAtZero
    {f g : WeaklyHolomorphicModularFormGamma0ThreeChi3}
    (hf0 : f.IsHolomorphicAtZero) (hg0 : g.IsHolomorphicAtZero) (a : ℂ) :
    (subScaledForm f g a).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def] at hf0 hg0 ⊢
  intro n hn
  change (f.qExpansionZero - a • g.qExpansionZero).coeff n = 0
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  rw [hf0 n hn, hg0 n hn, mul_zero, sub_zero]

/-- Pole-lowering expansion for forms in `M₅^!(Γ₀(3), χ₃)` that are holomorphic at the cusp `0`
and have pole order at most `N` at the cusp `∞`. -/
theorem poleLoweringExpansion (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf0 : f.IsHolomorphicAtZero) (N : ℕ)
    (hpole : ∀ n : ℤ, n < -(N : ℤ) → f.qExpansionInfty.coeff n = 0) :
    ∃ (β : ℂ) (α : ℕ → ℂ),
      (∀ τ : ℍ, f τ = β * tMulFormCMF τ +
        ∑ j ∈ Finset.range (N + 1), α j * formCDivTPowMF j τ) ∧
      f.qExpansionInfty = β • (tLaurent ℂ * cLaurent ℂ) +
        ∑ j ∈ Finset.range (N + 1), α j • (cLaurent ℂ / tLaurent ℂ ^ j) := by
  induction N generalizing f with
  | zero =>
    have hfhol : f.IsHolomorphic :=
      (f.isHolomorphic_def).mpr ⟨fun n hn ↦ hpole n (by simpa using hn), hf0⟩
    obtain ⟨c₀, c₁, hpt, hinf, _⟩ := holomorphic_mem_span_formC_tMulFormC f hfhol
    refine ⟨c₁, fun j ↦ if j = 0 then c₀ else 0, fun τ ↦ ?_, ?_⟩
    · rw [Finset.sum_range_one]
      simp only [↓reduceIte, formCDivTPowMF_apply, pow_zero, div_one, ← formCMF_apply]
      rw [hpt τ, add_comm]
    · rw [Finset.sum_range_one]
      simp only [↓reduceIte, pow_zero, div_one]
      rw [hinf, add_comm]
  | succ N ih =>
    set a : ℂ := f.qExpansionInfty.coeff (-((N + 1 : ℕ) : ℤ))
    set f' := subScaledForm f (formCDivTPowMF (N + 1)) a
    have hf0' : f'.IsHolomorphicAtZero :=
      subScaledForm_isHolomorphicAtZero hf0 (formCDivTPowMF_isHolomorphicAtZero (N + 1)) a
    have hpole' : ∀ n : ℤ, n < -(N : ℤ) → f'.qExpansionInfty.coeff n = 0 := by
      intro n hn
      change (f.qExpansionInfty - a • (formCDivTPowMF (N + 1)).qExpansionInfty).coeff n = 0
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
        formCDivTPowMF_qExpansionInfty]
      have hle : n ≤ -((N + 1 : ℕ) : ℤ) := by omega
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rw [hpole n hlt, coeff_cLaurent_div_tLaurent_pow_of_lt ℂ (N + 1) hlt, mul_zero, sub_zero]
      · rw [coeff_cLaurent_div_tLaurent_pow_leading ℂ (N + 1), mul_one, sub_self]
    obtain ⟨β, α', hpt', hinf'⟩ := ih f' hf0' hpole'
    refine ⟨β, fun j ↦ if j = N + 1 then a else α' j, fun τ ↦ ?_, ?_⟩
    · rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum :
          (∑ j ∈ Finset.range (N + 1),
            (if j = N + 1 then a else α' j) * formCDivTPowMF j τ) =
            ∑ j ∈ Finset.range (N + 1), α' j * formCDivTPowMF j τ :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne)]
      rw [hsum]
      have hf'_pt : f' τ = f τ - a * formCDivTPowMF (N + 1) τ := rfl
      have hsub := hpt' τ
      rw [hf'_pt, sub_eq_iff_eq_add] at hsub
      rw [hsub]
      ring
    · rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum :
          (∑ j ∈ Finset.range (N + 1),
            (if j = N + 1 then a else α' j) • (cLaurent ℂ / tLaurent ℂ ^ j)) =
            ∑ j ∈ Finset.range (N + 1), α' j • (cLaurent ℂ / tLaurent ℂ ^ j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne)]
      rw [hsum]
      have hf'_inf : f'.qExpansionInfty =
          f.qExpansionInfty - a • (cLaurent ℂ / tLaurent ℂ ^ (N + 1)) := by
        change f.qExpansionInfty - a • (formCDivTPowMF (N + 1)).qExpansionInfty = _
        rw [formCDivTPowMF_qExpansionInfty]
      rw [hf'_inf, sub_eq_iff_eq_add] at hinf'
      rw [hinf']
      abel

/-! ### 3. `ℤ_{(p)}`-Integrality via Triangular Elimination -/

private theorem pAdic_poleLowering_laurent {p : ℕ} (hp : Nat.Prime p) (M : ℕ) (G : ℚ⸨X⸩)
    (hGp : IsPAdicLaurent p G)
    (hGpole : ∀ n : ℤ, n < -(M : ℤ) → G.coeff n = 0) :
    ∃ (α : ℕ → ℚ) (R : ℚ⸨X⸩),
      (∀ j ∈ Finset.range (M + 1), IsPAdicRat p (α j)) ∧
      (∀ j : ℕ, M < j → α j = 0) ∧
      IsPAdicLaurent p R ∧
      (∀ n : ℤ, n ≤ 0 → R.coeff n = 0) ∧
      G = R + ∑ j ∈ Finset.range (M + 1), α j • (cLaurent ℚ / tLaurent ℚ ^ j) := by
  induction M generalizing G with
  | zero =>
    have h0p : IsPAdicRat p (G.coeff 0) := (isPAdicLaurent_def p G).mp hGp 0
    refine ⟨fun j ↦ if j = 0 then G.coeff 0 else 0,
      G - (G.coeff 0) • (cLaurent ℚ / tLaurent ℚ ^ 0), ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hj)
      subst hj0
      simpa using h0p
    · intro j hj
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne')]
    · exact isPAdicLaurent_sub hp hGp
        (isPAdicLaurent_smul hp h0p (isPAdicLaurent_cLaurent_div_tLaurent_pow hp 0))
    · intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le hn with hlt | rfl
      · rw [hGpole n (by simpa using hlt),
          coeff_cLaurent_div_tLaurent_pow_of_lt ℚ 0 (by simpa using hlt), mul_zero, sub_zero]
      · rw [show (0 : ℤ) = -(0 : ℕ) by rfl, coeff_cLaurent_div_tLaurent_pow_leading ℚ 0,
          mul_one, sub_self]
    · rw [Finset.sum_range_one]
      simp only [↓reduceIte, sub_add_cancel]
  | succ M ih =>
    set a : ℚ := G.coeff (-((M + 1 : ℕ) : ℤ))
    have hap : IsPAdicRat p a := (isPAdicLaurent_def p G).mp hGp _
    set G' : ℚ⸨X⸩ := G - a • (cLaurent ℚ / tLaurent ℚ ^ (M + 1))
    have hG'p : IsPAdicLaurent p G' :=
      isPAdicLaurent_sub hp hGp
        (isPAdicLaurent_smul hp hap (isPAdicLaurent_cLaurent_div_tLaurent_pow hp (M + 1)))
    have hG'pole : ∀ n : ℤ, n < -(M : ℤ) → G'.coeff n = 0 := by
      intro n hn
      simp only [G', HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      have hle : n ≤ -((M + 1 : ℕ) : ℤ) := by omega
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rw [hGpole n hlt, coeff_cLaurent_div_tLaurent_pow_of_lt ℚ (M + 1) hlt, mul_zero, sub_zero]
      · rw [coeff_cLaurent_div_tLaurent_pow_leading ℚ (M + 1), mul_one, sub_self]
    obtain ⟨α', R, hα'p, hα'z, hRp, hRle, hG'eq⟩ := ih G' hG'p hG'pole
    refine ⟨fun j ↦ if j = M + 1 then a else α' j, R, ?_, ?_, hRp, hRle, ?_⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      dsimp only
      by_cases hjm : j = M + 1
      · simp [hjm, hap]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
        exact hα'p j (Finset.mem_range.mpr (by omega))
    · intro j hj
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne')]
      exact hα'z j (by omega)
    · rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum :
          (∑ j ∈ Finset.range (M + 1),
            (if j = M + 1 then a else α' j) • (cLaurent ℚ / tLaurent ℚ ^ j)) =
            ∑ j ∈ Finset.range (M + 1), α' j • (cLaurent ℚ / tLaurent ℚ ^ j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne)]
      rw [hsum, ← add_assoc, ← hG'eq]
      simp [G', sub_add_cancel]

/-- Pole-lowering expansion with `ℤ_{(p)}`-integrality when the `q`-expansion at `∞` has
coefficients in `ℤ_{(p)}`. -/
theorem poleLoweringExpansion_pAdic (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf0 : f.IsHolomorphicAtZero) (N : ℕ)
    (hpole : ∀ n : ℤ, n < -(N : ℤ) → f.qExpansionInfty.coeff n = 0)
    {p : ℕ} (hp : Nat.Prime p) (F : ℚ⸨X⸩) (hFp : IsPAdicLaurent p F)
    (hFmap : ∀ n : ℤ, f.qExpansionInfty.coeff n = algebraMap ℚ ℂ (F.coeff n)) :
    ∃ (β : ℚ) (α : ℕ → ℚ),
      IsPAdicRat p β ∧ (∀ j ∈ Finset.range (N + 1), IsPAdicRat p (α j)) ∧
      (∀ j : ℕ, N < j → α j = 0) ∧
      F = β • (tLaurent ℚ * cLaurent ℚ) +
        ∑ j ∈ Finset.range (N + 1), α j • (cLaurent ℚ / tLaurent ℚ ^ j) ∧
      (∀ τ : ℍ, f τ = (β : ℂ) * tMulFormCMF τ +
        ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * formCDivTPowMF j τ) := by
  have hFpole : ∀ n : ℤ, n < -(N : ℤ) → F.coeff n = 0 := by
    intro n hn
    apply (algebraMap ℚ ℂ).injective
    rw [← hFmap n, hpole n hn, map_zero]
  obtain ⟨α, R, hαp, hαz, hRp, hRle, hF_eq⟩ := pAdic_poleLowering_laurent hp N F hFp hFpole
  set β : ℚ := R.coeff 1
  have hβp : IsPAdicRat p β := (isPAdicLaurent_def p R).mp hRp 1
  obtain ⟨βC, αC, hptC, hinfC⟩ := poleLoweringExpansion f hf0 N hpole
  have hcoeff_eq : ∀ n : ℤ,
      βC * (tLaurent ℂ * cLaurent ℂ).coeff n +
        ∑ j ∈ Finset.range (N + 1), (αC j - (α j : ℂ)) * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n =
      algebraMap ℚ ℂ (R.coeff n) := by
    intro n
    have h1 : f.qExpansionInfty.coeff n =
        βC * (tLaurent ℂ * cLaurent ℂ).coeff n +
          ∑ j ∈ Finset.range (N + 1), αC j * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n := by
      simp [hinfC]
    have h2 : f.qExpansionInfty.coeff n =
        algebraMap ℚ ℂ (R.coeff n) +
          ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n := by
      rw [hFmap n, hF_eq, HahnSeries.coeff_add, map_add, HahnSeries.coeff_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, ← coeff_cLaurent_div_tLaurent_pow_map j n]
      rfl
    have h12 := h1.symm.trans h2
    calc
      βC * (tLaurent ℂ * cLaurent ℂ).coeff n +
          ∑ j ∈ Finset.range (N + 1),
            (αC j - (α j : ℂ)) * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n
          = (βC * (tLaurent ℂ * cLaurent ℂ).coeff n +
              ∑ j ∈ Finset.range (N + 1), αC j * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n) -
              ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * (cLaurent ℂ / tLaurent ℂ ^ j).coeff n := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            ring
      _ = algebraMap ℚ ℂ (R.coeff n) := by
            rw [h12]
            ring
  have hsum_neg : ∀ j : ℕ, j ≤ N →
      ∑ k ∈ Finset.range (N + 1),
        (αC k - (α k : ℂ)) * (cLaurent ℂ / tLaurent ℂ ^ k).coeff (-(j : ℤ)) = 0 := by
    intro j _
    have h := hcoeff_eq (-(j : ℤ))
    rw [coeff_tLaurent_mul_cLaurent_of_le_zero ℂ (by omega), mul_zero, zero_add,
      hRle (-(j : ℤ)) (by omega), map_zero] at h
    exact h
  have hα_sub : ∀ d k : ℕ, k ≤ N → N - k ≤ d → αC k - (α k : ℂ) = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk hdk
      have hkN : k = N := by omega
      subst k
      have h := hsum_neg N le_rfl
      rw [Finset.sum_eq_single N] at h
      · simpa [coeff_cLaurent_div_tLaurent_pow_leading ℂ N] using h
      · intro m hm hmN
        have hm_lt : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmN
        rw [coeff_cLaurent_div_tLaurent_pow_of_lt ℂ m (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot
    | succ d ih =>
      intro k hk hdk
      by_cases hle : N - k ≤ d
      · exact ih k hk hle
      · have h := hsum_neg k hk
        rw [Finset.sum_eq_single k] at h
        · simpa [coeff_cLaurent_div_tLaurent_pow_leading ℂ k] using h
        · intro m hm hmk
          have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rcases lt_or_gt_of_ne hmk with hlt | hgt
          · rw [coeff_cLaurent_div_tLaurent_pow_of_lt ℂ m (by omega), mul_zero]
          · rw [ih m hmN (by omega), zero_mul]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)) hnot
  have hα_eq : ∀ j ∈ Finset.range (N + 1), αC j = (α j : ℂ) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact sub_eq_zero.mp (hα_sub (N - j) j hjN le_rfl)
  have hβ_eq : βC = (β : ℂ) := by
    have h := hcoeff_eq 1
    have hsum0 :
        (∑ j ∈ Finset.range (N + 1),
          (αC j - (α j : ℂ)) * (cLaurent ℂ / tLaurent ℂ ^ j).coeff 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hα_eq j hj, sub_self, zero_mul]
    rw [coeff_tLaurent_mul_cLaurent_one ℂ, mul_one, hsum0, add_zero] at h
    simpa [β] using h
  refine ⟨β, α, hβp, hαp, hαz, ?_, ?_⟩
  · ext n
    apply (algebraMap ℚ ℂ).injective
    rw [← hFmap n, hinfC, hβ_eq]
    have hsumC :
        (∑ j ∈ Finset.range (N + 1), αC j • (cLaurent ℂ / tLaurent ℂ ^ j)) =
          ∑ j ∈ Finset.range (N + 1), (α j : ℂ) • (cLaurent ℂ / tLaurent ℂ ^ j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hα_eq j hj]
    rw [hsumC]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sum,
      map_add, map_mul, map_sum, coeff_tLaurent_mul_cLaurent_map,
      coeff_cLaurent_div_tLaurent_pow_map]
    rfl
  · intro τ
    rw [hptC τ, hβ_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hα_eq j hj]

end Papers.arxiv_2606_15462
