module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.WordOps

import Mathlib.Tactic.Ring

/-!
# Mould Action on Formal Vector Fields and Symmetry Representations

Formalizes the action `Act^{M^•}(X) = ∑_{n ∈ A^*} M^n B_n` of a mould on a homogeneous family
of formal vector fields, anti-multiplicativity `Act^M ∘ Act^N = Act^{N × M}`, the derivation
representation `actDeriv` for alternal moulds, and the algebra endomorphism representation
`actAlgHom` for symmetral moulds from Section 3 of Jacky Cresson and Jordy
Palafox, "Variance of vector fields -- Definition and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.actCoeff`, `Papers.arxiv_2601_05382.act`,
  `Papers.arxiv_2601_05382.coeff_act_eq_sum_wordsUpTo`: formal mould action on
  `FormalSeries d` and finite-sum truncation stability.
- `Papers.arxiv_2601_05382.act_letterMould`, `Papers.arxiv_2601_05382.act_mul`,
  `Papers.arxiv_2601_05382.act_pow`: single-letter evaluation, anti-multiplicativity
  `act B M ∘ₗ act B N = act B (N * M)`, and power law.
- `Papers.arxiv_2601_05382.actDeriv`, `Papers.arxiv_2601_05382.actAlgHom`:
  derivation representation of alternal moulds and `ℂ`-algebra endomorphism representation of
  symmetral moulds.

## Source correspondence

- `main.tex` (`\label{universal}`, lines 242–270).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- None in the mould action theorems formalized here.
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Mould action `Act^{M^•}` and algebraic properties -/

section MouldAction

variable {d : ℕ}

/-- Coefficient of monomial `e` in `Act^M(B)(f) = ∑_{w} M^w B_w(f)`. -/
noncomputable def actCoeff (B : (Fin d → ℤ) → FormalVF d) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) : ℂ :=
  ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree, M w * coeff e (wordOp B w f)

/-- Formal action `Act^{M^•}(B) = ∑_{w} M^w B_w` as a `ℂ`-linear endomorphism of
`FormalSeries d`. -/
noncomputable def act (B : (Fin d → ℤ) → FormalVF d) (M : Mould (Fin d → ℤ)) :
    Module.End ℂ (FormalSeries d) where
  toFun f := ofCoeff (actCoeff B M f)
  map_add' f g := by
    ext e
    simp [actCoeff, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext e
    simp only [actCoeff, coeff_ofCoeff, RingHom.id_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring

theorem coeff_act (B : (Fin d → ℤ) → FormalVF d) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (act B M f) =
      ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree, M w * coeff e (wordOp B w f) := by
  change coeff e (ofCoeff (actCoeff B M f)) = _
  rw [coeff_ofCoeff, actCoeff]

theorem coeff_act_eq_sum_wordsUpTo (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (f : FormalSeries d) (e : Fin d →₀ ℕ)
    {S : Finset (Fin d → ℤ)} (hS : preparedIndexFinset d e.degree ⊆ S)
    {N : ℕ} (hN : e.degree ≤ N) :
    coeff e (act B M f) = ∑ w ∈ wordsUpTo S N, M w * coeff e (wordOp B w f) := by
  rw [coeff_act]
  have hsub : wordsUpTo (preparedIndexFinset d e.degree) e.degree ⊆ wordsUpTo S N := by
    intro w hw
    rw [mem_wordsUpTo_iff] at hw ⊢
    exact ⟨hw.1.trans hN, fun x hx ↦ hS (hw.2 x hx)⟩
  refine Finset.sum_subset hsub fun w _ hwnot ↦ ?_
  rw [mem_wordsUpTo_iff, not_and_or, not_le] at hwnot
  rcases hwnot with hlen | hnotS
  · rw [coeff_wordOp_eq_zero_of_degree_lt B hB.raisesDeg w f hlen, mul_zero]
  · push Not at hnotS
    rw [coeff_wordOp_eq_zero_of_notMem_prepared B hB f hnotS, mul_zero]

@[simp] theorem act_zero (B : (Fin d → ℤ) → FormalVF d) : act B (0 : Mould (Fin d → ℤ)) = 0 := by
  ext f e
  simp [coeff_act]

@[simp] theorem act_one (B : (Fin d → ℤ) → FormalVF d) :
    act B (1 : Mould (Fin d → ℤ)) = LinearMap.id := by
  ext f e
  rw [coeff_act, LinearMap.id_apply, Finset.sum_eq_single []]
  · simp
  · intro w _ hw
    simp [Mould.one_apply, hw]
  · intro hnil
    exact absurd (mem_wordsUpTo_iff.mpr ⟨Nat.zero_le _, by simp⟩) hnil

@[simp] theorem act_add (B : (Fin d → ℤ) → FormalVF d) (M N : Mould (Fin d → ℤ)) :
    act B (M + N) = act B M + act B N := by
  ext f e
  simp [coeff_act, add_mul, Finset.sum_add_distrib]

@[simp] theorem act_sub (B : (Fin d → ℤ) → FormalVF d) (M N : Mould (Fin d → ℤ)) :
    act B (M - N) = act B M - act B N := by
  ext f e
  simp [coeff_act, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem act_neg (B : (Fin d → ℤ) → FormalVF d) (M : Mould (Fin d → ℤ)) :
    act B (-M) = -act B M := by
  ext f e
  simp [coeff_act]

@[simp] theorem act_smul (B : (Fin d → ℤ) → FormalVF d) (c : ℂ) (M : Mould (Fin d → ℤ)) :
    act B (c • M) = c • act B M := by
  ext f e
  simp [coeff_act, mul_assoc, Finset.mul_sum]

theorem act_letterMould (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (c : Fin d → ℤ) :
    act B (Mould.letterMould c) = (B c).toLinearMap := by
  ext f e
  rw [coeff_act, Derivation.coeFn_coe]
  by_cases hc : c ∈ preparedIndexFinset d e.degree
  · by_cases he : 1 ≤ e.degree
    · have hmem : [c] ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree := by
        rw [mem_wordsUpTo_iff]
        exact ⟨by simp [he], fun x hx ↦ (List.mem_singleton.mp hx).symm ▸ hc⟩
      rw [Finset.sum_eq_single [c]]
      · simp
      · intro w _ hwc
        simp [Mould.letterMould_apply, hwc]
      · intro hnot
        exact absurd hmem hnot
    · have he0 : e.degree = 0 := by omega
      have hsum : ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
          Mould.letterMould c w * coeff e (wordOp B w f) = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [mem_wordsUpTo_iff] at hw
        have hne : w ≠ [c] := fun h ↦ by subst h; simp at hw; omega
        simp [Mould.letterMould_apply, hne]
      rw [hsum]
      by_cases hBc : B c = 0
      · simp [hBc]
      · have hfam := (isHomogFamily_iff.mp hB) c
        have hdeg : 1 ≤ totalDeg c := hfam.2.resolve_left hBc
        exact (hfam.1.coeff_eq_zero_of_lt_add (k := 0)
          (fun m hm ↦ absurd hm (Nat.not_lt_zero _)) (by omega)).symm
  · have hsum : ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
        Mould.letterMould c w * coeff e (wordOp B w f) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [mem_wordsUpTo_iff] at hw
      have hne : w ≠ [c] := fun h ↦ by subst h; exact hc (hw.2 c (by simp))
      simp [Mould.letterMould_apply, hne]
    rw [hsum]
    have hsing : coeff e (wordOp B [c] f) = 0 :=
      coeff_wordOp_eq_zero_of_notMem_prepared B hB f ⟨c, by simp, hc⟩
    simpa using hsing.symm

/-- Anti-multiplicativity of mould action: `Act^M(B) ∘ Act^N(B) = Act^{N × M}(B)` (matching
the reversed operator convention `B_{n₁...n_r} = B_{n_r} ∘ ... ∘ B_{n_1}`). -/
theorem act_mul (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M N : Mould (Fin d → ℤ)) :
    act B M ∘ₗ act B N = act B (N * M) := by
  ext f e
  rw [LinearMap.comp_apply, coeff_act]
  let S := preparedIndexFinset d e.degree
  let K := e.degree
  let G : FormalSeries d := ∑ v ∈ wordsUpTo S K, N v • wordOp B v f
  have hG : ∀ m : Fin d →₀ ℕ, m.degree < K + 1 → coeff m (act B N f - G) = 0 := by
    intro m hm
    rw [map_sub, sub_eq_zero]
    have hm_le : m.degree ≤ K := Nat.lt_succ_iff.mp hm
    have hsub : preparedIndexFinset d m.degree ⊆ S := by
      intro x hx
      rw [mem_preparedIndexFinset] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Int.ofNat_le.mpr hm_le)⟩
    rw [coeff_act_eq_sum_wordsUpTo B hB N f m hsub hm_le]
    simp only [G, map_sum, coeff_smul]
  have hterm : ∀ u ∈ wordsUpTo S K,
      coeff e (wordOp B u (act B N f)) = coeff e (wordOp B u G) := by
    intro u _
    have hdiff : coeff e (wordOp B u (act B N f - G)) = 0 :=
      coeff_wordOp_eq_zero_of_lt_add B hB.raisesDeg u hG (by dsimp [K]; omega)
    rw [map_sub, map_sub, sub_eq_zero] at hdiff
    exact hdiff
  calc ∑ u ∈ wordsUpTo S K, M u * coeff e (wordOp B u (act B N f))
      = ∑ u ∈ wordsUpTo S K, M u * coeff e (wordOp B u G) :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hterm u hu]
    _ = ∑ v ∈ wordsUpTo S K, ∑ u ∈ wordsUpTo S K,
          N v * M u * coeff e (wordOp B (v ++ u) f) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [G, map_sum, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [wordOp_append, LinearMap.comp_apply]
          ring
    _ = ∑ w ∈ wordsUpTo S K, (N * M) w * coeff e (wordOp B w f) := by
          rw [← Finset.sum_product']
          let P := (wordsUpTo S K ×ˢ wordsUpTo S K).filter
            (fun vu : List (Fin d → ℤ) × List (Fin d → ℤ) ↦ vu.1.length + vu.2.length ≤ K)
          have hP : ∑ vu ∈ wordsUpTo S K ×ˢ wordsUpTo S K,
                N vu.1 * M vu.2 * coeff e (wordOp B (vu.1 ++ vu.2) f) =
              ∑ vu ∈ P, N vu.1 * M vu.2 * coeff e (wordOp B (vu.1 ++ vu.2) f) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨v, u⟩ hmem hnot ↦ ?_).symm
            simp only [Finset.mem_filter, not_and] at hnot
            have hlt : e.degree < (v ++ u).length := by
              rw [List.length_append]
              have := hnot hmem
              dsimp [K] at *; omega
            rw [coeff_wordOp_eq_zero_of_degree_lt B hB.raisesDeg (v ++ u) f hlt, mul_zero]
          rw [hP]
          have hsigma : ∑ w ∈ wordsUpTo S K, (N * M) w * coeff e (wordOp B w f) =
              ∑ wi ∈ (wordsUpTo S K).sigma (fun w ↦ (Finset.univ : Finset (Fin (w.length + 1)))),
                N (wi.1.take wi.2.val) * M (wi.1.drop wi.2.val) *
                  coeff e (wordOp B wi.1 f) := by
            rw [Finset.sum_sigma (wordsUpTo S K)
              (fun w ↦ (Finset.univ : Finset (Fin (w.length + 1))))
              (fun wi ↦ N (wi.1.take wi.2.val) * M (wi.1.drop wi.2.val) *
                coeff e (wordOp B wi.1 f))]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Mould.mul_apply_fin, Finset.sum_mul]
          rw [hsigma]
          refine Finset.sum_nbij'
            (fun ⟨v, u⟩ ↦ ⟨v ++ u, ⟨v.length, by
              have hv : v.length ≤ (v ++ u).length := by simp
              omega⟩⟩)
            (fun ⟨w, i⟩ ↦ (w.take i.val, w.drop i.val))
            ?_ ?_ ?_ ?_ ?_
          · rintro ⟨v, u⟩ hvu
            simp only [P, Finset.mem_filter, Finset.mem_product, mem_wordsUpTo_iff] at hvu
            simp only [Finset.mem_sigma, mem_wordsUpTo_iff, Finset.mem_univ, and_true,
              List.length_append, List.mem_append]
            exact ⟨hvu.2, fun x hx ↦ hx.elim (hvu.1.1.2 x) (hvu.1.2.2 x)⟩
          · rintro ⟨w, i⟩ hwi
            simp only [Finset.mem_sigma, mem_wordsUpTo_iff, Finset.mem_univ, and_true] at hwi
            simp only [P, Finset.mem_filter, Finset.mem_product, mem_wordsUpTo_iff]
            have h1 : (w.take i.val).length ≤ K := by
              simp only [List.length_take]; omega
            have h2 : (w.drop i.val).length ≤ K := by
              simp only [List.length_drop]; omega
            have h3 : (w.take i.val).length + (w.drop i.val).length ≤ K := by
              rw [← List.length_append, List.take_append_drop]; exact hwi.1
            exact ⟨⟨⟨h1, fun x hx ↦ hwi.2 x (List.mem_of_mem_take hx)⟩,
              ⟨h2, fun x hx ↦ hwi.2 x (List.mem_of_mem_drop hx)⟩⟩, h3⟩
          · rintro ⟨v, u⟩ _
            exact Prod.ext (List.take_left) (List.drop_left)
          · rintro ⟨w, i⟩ _
            have hlen : (w.take i.val).length = i.val :=
              List.length_take_of_le (Nat.lt_succ_iff.mp i.isLt)
            refine Sigma.ext (List.take_append_drop i.val w) ?_
            exact (Fin.heq_ext_iff (by simp)).mpr (by simpa using hlen)
          · rintro ⟨v, u⟩ _
            rw [List.take_left, List.drop_left]
    _ = coeff e (act B (N * M) f) := (coeff_act B (N * M) f e).symm

theorem act_pow (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (k : ℕ) :
    act B (M ^ k) = (act B M) ^ k := by
  induction k with
  | zero => simp [pow_zero, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, pow_succ', Module.End.mul_eq_comp, ← ih, act_mul B hB M (M ^ k)]

/-! ### 2. Derivation and algebra homomorphism representations -/

private lemma coeff_act_mul_expand (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (f g : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (act B M (f * g)) =
      ∑ e₁₂ ∈ Finset.antidiagonal e,
        ∑ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁₂.1.degree,
          ∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁₂.2.degree,
            List.shufSum M u v * coeff e₁₂.1 (wordOp B u f) * coeff e₁₂.2 (wordOp B v g) := by
  let S := preparedIndexFinset d e.degree
  let K := e.degree
  rw [coeff_act]
  have h1 : ∀ w ∈ wordsUpTo S K,
      M w * coeff e (wordOp B w (f * g)) =
        ∑ e₁₂ ∈ Finset.antidiagonal e,
          ((subseqSplits w).map fun p ↦
            M w * (coeff e₁₂.1 (wordOp B p.1 f) * coeff e₁₂.2 (wordOp B p.2 g))).sum := by
    intro w _
    rw [wordOp_mul, map_list_sum, List.map_map]
    have hpull : ∀ (c : ℂ) (φ : List (Fin d → ℤ) × List (Fin d → ℤ) → ℂ)
        (ls : List (List (Fin d → ℤ) × List (Fin d → ℤ))),
        c * (ls.map φ).sum = (ls.map fun p ↦ c * φ p).sum := by
      intro c φ ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, mul_add]
    have hcoeff_sum :
        ((subseqSplits w).map (coeff e ∘ fun p ↦ wordOp B p.1 f * wordOp B p.2 g)).sum =
          ∑ e₁₂ ∈ Finset.antidiagonal e, ((subseqSplits w).map fun p ↦
            coeff e₁₂.1 (wordOp B p.1 f) * coeff e₁₂.2 (wordOp B p.2 g)).sum := by
      clear * -
      induction subseqSplits w with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, coeff_mul, ih,
          Finset.sum_add_distrib]
    rw [hcoeff_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e₁₂ _ ↦ hpull _ _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ he₁₂ ↦ ?_
  rw [Finset.mem_antidiagonal] at he₁₂
  dsimp only at he₁₂
  have hdeg : e₁.degree + e₂.degree = K := by dsimp [K]; rw [← map_add, he₁₂]
  rw [sum_wordsUpTo_eq_sum_range]
  have hduality : ∀ r ∈ Finset.range (K + 1),
      ∑ w ∈ wordsOfLen S r, ((subseqSplits w).map fun p ↦
          M w * (coeff e₁ (wordOp B p.1 f) * coeff e₂ (wordOp B p.2 g))).sum =
        ∑ i ∈ Finset.range (r + 1), ∑ u ∈ wordsOfLen S i, ∑ v ∈ wordsOfLen S (r - i),
          List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) := by
    intro r _
    rw [sum_wordsOfLen_subseqSplits S r (fun w u v ↦
      M w * (coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g)))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    have hpullR : ∀ (φ : List (Fin d → ℤ) → ℂ) (c : ℂ) (ls : List (List (Fin d → ℤ))),
        (ls.map fun w ↦ φ w * c).sum = (ls.map φ).sum * c := by
      intro φ c ls; induction ls with | nil => simp | cons _ _ ihs => simp [ihs, add_mul]
    rw [hpullR, ← List.shufSum_def, mul_assoc]
  rw [Finset.sum_congr rfl hduality]
  rw [Finset.sum_sigma' (Finset.range (K + 1)) (fun r ↦ Finset.range (r + 1))]
  let T := (Finset.range (e₁.degree + 1) ×ˢ Finset.range (e₂.degree + 1))
  have hbij :
      (∑ ri ∈ (Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1)),
        ∑ u ∈ wordsOfLen S ri.2, ∑ v ∈ wordsOfLen S (ri.1 - ri.2),
          List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g)) =
      ∑ ij ∈ T, ∑ u ∈ wordsOfLen S ij.1, ∑ v ∈ wordsOfLen S ij.2,
          List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) := by
    let Rset := ((Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1))).filter
      (fun ri : Σ r, ℕ ↦ ri.2 ≤ e₁.degree ∧ ri.1 - ri.2 ≤ e₂.degree)
    have hfilt : (∑ ri ∈ (Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1)),
          ∑ u ∈ wordsOfLen S ri.2, ∑ v ∈ wordsOfLen S (ri.1 - ri.2),
            List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g)) =
        ∑ ri ∈ Rset, ∑ u ∈ wordsOfLen S ri.2, ∑ v ∈ wordsOfLen S (ri.1 - ri.2),
            List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨r, i⟩ hmem hnot ↦ ?_).symm
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hcases : e₁.degree < i ∨ e₂.degree < r - i := by
        by_cases hi : i ≤ e₁.degree
        · exact Or.inr (hnot hmem hi)
        · exact Or.inl (Nat.lt_of_not_le hi)
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      rw [mem_wordsOfLen_iff] at hu hv
      rcases hcases with hlt1 | hlt2
      · rw [coeff_wordOp_eq_zero_of_degree_lt B hB.raisesDeg u f (hu.1.symm ▸ hlt1),
          mul_zero, zero_mul]
      · rw [coeff_wordOp_eq_zero_of_degree_lt B hB.raisesDeg v g (hv.1.symm ▸ hlt2),
          mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun ⟨r, i⟩ ↦ (i, r - i)) (fun ⟨i, j⟩ ↦ ⟨i + j, i⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, i⟩ hri
      simp only [Rset, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hri
      simp only [T, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_product, Finset.mem_range] at hij
      simp only [Rset, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨r, i⟩ hri
      simp only [Rset, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hri
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨i, j⟩ _
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨r, i⟩ _
      rfl
  rw [hbij]
  dsimp [T]
  rw [Finset.sum_product]
  have hswap : (∑ i ∈ Finset.range (e₁.degree + 1), ∑ j ∈ Finset.range (e₂.degree + 1),
        ∑ u ∈ wordsOfLen S i, ∑ v ∈ wordsOfLen S j,
          List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g)) =
      ∑ i ∈ Finset.range (e₁.degree + 1), ∑ u ∈ wordsOfLen S i,
        ∑ v ∈ wordsUpTo S e₂.degree,
          List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_wordsUpTo_eq_sum_range]
  rw [hswap, ← sum_wordsUpTo_eq_sum_range]

private lemma coeff_act_eq_sum_wordsUpTo_left (B : (Fin d → ℤ) → FormalVF d)
    (hB : IsHomogFamily B) (M : Mould (Fin d → ℤ)) (f : FormalSeries d) (e e₁ : Fin d →₀ ℕ)
    (hdeg : e₁.degree ≤ e.degree) :
    coeff e₁ (act B M f) = ∑ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree,
      M u * coeff e₁ (wordOp B u f) := by
  have hsub : preparedIndexFinset d e₁.degree ⊆ preparedIndexFinset d e.degree := by
    intro x hx
    rw [mem_preparedIndexFinset] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Int.ofNat_le.mpr hdeg)⟩
  exact coeff_act_eq_sum_wordsUpTo B hB M f e₁ hsub le_rfl

/-- An alternal mould `M` acts as a formal `ℂ`-derivation `Act^M(B)` on `FormalSeries d`. -/
noncomputable def actDeriv (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (hM : M.IsAlternal) : FormalVF d where
  toLinearMap := act B M
  map_one_eq_zero' := by
    ext e
    rw [coeff_act, coeff_zero, Finset.sum_eq_zero]
    intro w _
    cases w with
    | nil => simp [(Mould.isAlternal_iff.mp hM).1]
    | cons a u =>
      have h1 : wordOp B (a :: u) (1 : FormalSeries d) = 0 := by
        rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero,
          map_zero]
      rw [h1, coeff_zero, mul_zero]
  leibniz' f g := by
    ext e
    rw [coeff_act_mul_expand B hB M f g e, map_add, smul_eq_mul, smul_eq_mul,
      mul_comm g (act B M f), coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ he₁₂ ↦ ?_
    rw [Finset.mem_antidiagonal] at he₁₂
    dsimp only at he₁₂
    have hdeg1 : e₁.degree ≤ e.degree := by rw [← he₁₂, map_add]; omega
    have hdeg2 : e₂.degree ≤ e.degree := by rw [← he₁₂, map_add]; omega
    have hshuf : ∀ u v : List (Fin d → ℤ),
        List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) =
          ((1 : Mould (Fin d → ℤ)) u * M v + M u * (1 : Mould (Fin d → ℤ)) v) *
            coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) := fun u v ↦ by
      rw [hM.shufSum_eq u v]
    simp_rw [hshuf]
    have hsplit : ∀ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree,
        (∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
          ((1 : Mould (Fin d → ℤ)) u * M v + M u * (1 : Mould (Fin d → ℤ)) v) *
            coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g)) =
        (∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
          (1 : Mould (Fin d → ℤ)) u * coeff e₁ (wordOp B u f) *
            (M v * coeff e₂ (wordOp B v g))) +
        (∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
          (M u * coeff e₁ (wordOp B u f)) *
            ((1 : Mould (Fin d → ℤ)) v * coeff e₂ (wordOp B v g))) := by
      intro u _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hnil1 : [] ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree :=
      mem_wordsUpTo_iff.mpr ⟨Nat.zero_le _, by simp⟩
    have hnil2 : [] ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree :=
      mem_wordsUpTo_iff.mpr ⟨Nat.zero_le _, by simp⟩
    have ht1 : (∑ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree,
          ∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
            (1 : Mould (Fin d → ℤ)) u * coeff e₁ (wordOp B u f) *
              (M v * coeff e₂ (wordOp B v g))) =
        coeff e₁ f * coeff e₂ (act B M g) := by
      rw [Finset.sum_eq_single []]
      · simp [coeff_act_eq_sum_wordsUpTo_left B hB M g e e₂ hdeg2, Finset.mul_sum]
      · intro u _ hu; simp [Mould.one_apply, hu]
      · intro h; exact absurd hnil1 h
    have ht2 : (∑ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree,
          ∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
            (M u * coeff e₁ (wordOp B u f)) *
              ((1 : Mould (Fin d → ℤ)) v * coeff e₂ (wordOp B v g))) =
        coeff e₁ (act B M f) * coeff e₂ g := by
      have hin : ∀ u ∈ wordsUpTo (preparedIndexFinset d e.degree) e₁.degree,
          (∑ v ∈ wordsUpTo (preparedIndexFinset d e.degree) e₂.degree,
            (M u * coeff e₁ (wordOp B u f)) *
              ((1 : Mould (Fin d → ℤ)) v * coeff e₂ (wordOp B v g))) =
          (M u * coeff e₁ (wordOp B u f)) * coeff e₂ g := by
        intro u _
        rw [Finset.sum_eq_single []]
        · simp
        · intro v _ hv; simp [Mould.one_apply, hv]
        · intro h; exact absurd hnil2 h
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul,
        ← coeff_act_eq_sum_wordsUpTo_left B hB M f e e₁ hdeg1]
    rw [ht1, ht2]

@[simp] theorem actDeriv_toLinearMap (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (hM : M.IsAlternal) :
    (actDeriv B hB M hM).toLinearMap = act B M := by
  ext f e
  rfl

@[simp] theorem actDeriv_apply (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (hM : M.IsAlternal) (f : FormalSeries d) :
    actDeriv B hB M hM f = act B M f := by
  rfl

private lemma act_one_of_isSymmetral (B : (Fin d → ℤ) → FormalVF d)
    (M : Mould (Fin d → ℤ)) (hM : M.IsSymmetral) :
    act B M (1 : FormalSeries d) = 1 := by
  ext e
  rw [coeff_act]
  by_cases he : e = 0
  · subst he
    have h0 : wordsUpTo (preparedIndexFinset d (0 : Fin d →₀ ℕ).degree)
        (0 : Fin d →₀ ℕ).degree = {[]} := by
      ext w
      simp only [map_zero, mem_wordsUpTo_iff, Finset.mem_singleton]
      cases w <;> simp
    rw [h0, Finset.sum_singleton, (Mould.isSymmetral_iff.mp hM).1, wordOp_nil,
      LinearMap.id_apply, one_mul]
  · have hzero : (∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
        M w * coeff e (wordOp B w 1)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      cases w with
      | nil => simp [coeff_one, he]
      | cons a u =>
        have h1 : wordOp B (a :: u) (1 : FormalSeries d) = 0 := by
          rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero,
            map_zero]
        rw [h1, coeff_zero, mul_zero]
    rw [hzero, coeff_one, ite_eq_right he]

/-- A symmetral mould `M` acts as a `ℂ`-algebra endomorphism `Act^M(B)` of `FormalSeries d`. -/
noncomputable def actAlgHom (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (hM : M.IsSymmetral) : FormalSeries d →ₐ[ℂ] FormalSeries d where
  toFun := act B M
  map_one' := act_one_of_isSymmetral B M hM
  map_mul' f g := by
    ext e
    rw [coeff_act_mul_expand B hB M f g e, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ he₁₂ ↦ ?_
    rw [Finset.mem_antidiagonal] at he₁₂
    dsimp only at he₁₂
    have hdeg1 : e₁.degree ≤ e.degree := by rw [← he₁₂, map_add]; omega
    have hdeg2 : e₂.degree ≤ e.degree := by rw [← he₁₂, map_add]; omega
    have hprod : ∀ u v : List (Fin d → ℤ),
        List.shufSum M u v * coeff e₁ (wordOp B u f) * coeff e₂ (wordOp B v g) =
          (M u * coeff e₁ (wordOp B u f)) * (M v * coeff e₂ (wordOp B v g)) := by
      intro u v
      rw [(Mould.isSymmetral_iff.mp hM).2 u v]
      ring
    simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul,
      ← coeff_act_eq_sum_wordsUpTo_left B hB M f e e₁ hdeg1,
      ← coeff_act_eq_sum_wordsUpTo_left B hB M g e e₂ hdeg2]
  map_zero' := (act B M).map_zero
  map_add' := (act B M).map_add
  commutes' c := by
    have hc : algebraMap ℂ (FormalSeries d) c = c • (1 : FormalSeries d) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hc, LinearMap.map_smul, act_one_of_isSymmetral B M hM]

@[simp] theorem actAlgHom_apply (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    (M : Mould (Fin d → ℤ)) (hM : M.IsSymmetral) (f : FormalSeries d) :
    actAlgHom B hB M hM f = act B M f := by
  rfl

end MouldAction

end Papers.arxiv_2601_05382
