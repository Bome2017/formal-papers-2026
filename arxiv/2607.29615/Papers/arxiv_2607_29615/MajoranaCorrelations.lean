module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.DisorderLineStates
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.NoncommProd

/-!
# Majorana Edge Wave Functions, String Order, and Bulk 4-Point Correlators on the Disorder Line

This module formalizes all 1-point, 2-point, string, and 4-point Majorana fermion averages and
ground-state overlaps on the disorder-line states `disorderLineSpinState N s θ` of the quantum
$XY$ chain (`arXiv:2607.29615v1`), proved under standard Lean axioms:
1. **1-point Majorana averages and edge wave functions**: exact formulas for
   $\langle \Psi^\pm | a_n | \Psi^\pm \rangle = \bar{a}_n$,
   $\langle \Psi^\pm | b_n | \Psi^\pm \rangle = 0$,
   $\langle \Psi^\pm | i b_n a_n | \Psi^\pm \rangle = \cos(2\theta)$,
   $\langle \Psi^\mp | a_n | \Psi^\pm \rangle = 0$, and the tunneling overlap
   $\langle \Psi^- | i b_n | \Psi^+ \rangle = i\tilde{b}_n$, together with the left-edge
   identity $\bar{a}_0 = \langle \Psi^\pm | X_0 | \Psi^\pm \rangle = \pm\sin(2\theta)$,
   exponential decay $\bar{a}_n = (-1)^n \bar{a}_0 e^{-n/\xi(\theta)}$, infinite-chain
   normalization $\sum_{n=0}^\infty \bar{a}_n^2 = 1$, right-edge tunneling formula
   $i\tilde{b}_{N-1} = (-1)^{N-1}\sin(2\theta)$, mirror symmetry
   $|\tilde{b}_n| = |\bar{a}_{N-1-n}|$, and the constant string order parameter.
2. **2-point Majorana averages and overlaps**: exact evaluations for $i < j$ of
   $\langle \Psi^\pm | i b_i a_j | \Psi^\pm \rangle$,
   $\langle \Psi^\pm | i a_i b_j | \Psi^\pm \rangle = 0$,
   $\langle \Psi^- | i b_i a_j | \Psi^+ \rangle = 0$,
   $\langle \Psi^- | i a_i b_j | \Psi^+ \rangle$, the opposite-end overlap
   $\langle \Psi^- | i a_0 b_{N-1} | \Psi^+ \rangle = (-1)^N \sin^2(2\theta)$, and vanishing of
   pure $a_i a_j$ and $b_i b_j$ averages and overlaps for $i \neq j$.
3. **Bulk string correlator repair and 4-point Majorana correlator**: explicit disproof of the
   open-string index typo in `\eqref{StrCFunDL}` (`Finset.Ioo i j` yields $0$), the repaired
   constant half-open string correlator (`Finset.Ico i j` yields $\sin^2(2\theta)$), exact
   factorization and separation-independence of the 4-point bulk Majorana correlator
   $\mathfrak{G}_{ij} = \sin^4(2\theta)$, and vanishing of every multi-point pure-$a$ and
   pure-$b$ correlator of order $\ge 2$.

## Source correspondence

- Gennady Y. Chitov, "Unwithered Majorana fermions in the bulk of a quantum chain",
  `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`):
  - `\label{a1}`, `\label{Bover}`: `majoranaAExpect`, `inner_majoranaAOp_disorderLineSpinState`,
    `inner_majoranaAOp_zero_eq_pauliXOp`, `majoranaAExpect_eq_exp`, `hasSum_sq_majoranaAExpect`,
    `inner_stringOrderMajoranaAOp_disorderLineSpinState`,
    `inner_majoranaBOp_disorderLineSpinState`,
    `inner_I_smul_majoranaBOp_comp_majoranaAOp_disorderLineSpinState`,
    `inner_majoranaAOp_disorderLineSpinState_neg_pos`, `majoranaBOverlap`,
    `inner_I_smul_majoranaBOp_disorderLineSpinState_neg_pos`,
    `inner_I_smul_majoranaBOp_last_disorderLineSpinState`,
    `abs_majoranaBOverlap_eq_abs_majoranaAExpect`
  - `\label{MajGFmnB}`, `\label{OscDL}`:
    `inner_I_smul_majoranaBOp_comp_majoranaAOp_of_lt`,
    `inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt`,
    `inner_I_smul_majoranaBOp_comp_majoranaAOp_neg_pos_of_lt`,
    `inner_I_smul_majoranaAOp_comp_majoranaBOp_neg_pos_of_lt`,
    `inner_I_smul_majoranaAOp_zero_majoranaBOp_last_neg_pos`,
    `inner_majoranaAOp_comp_majoranaAOp_of_ne`, `inner_majoranaBOp_comp_majoranaBOp_of_ne`,
    `inner_majoranaAOp_comp_majoranaAOp_neg_pos_of_ne`,
    `inner_majoranaBOp_comp_majoranaBOp_neg_pos_of_ne`
  - `\label{StrCFunDL}`, Concluding remarks:
    `inner_majoranaStringCorrelator_open_eq_zero`,
    `inner_majoranaStringCorrelator_open_ne_sq`,
    `inner_majoranaStringCorrelator_halfOpen_eq`, `fourPointMajoranaCorrelator`,
    `fourPointMajoranaCorrelator_eq`,
    `inner_prod_majoranaAOp_disorderLineSpinState`, `inner_prod_majoranaBOp_disorderLineSpinState`

## Formalization Notes

- `\eqref{StrCFunDL}` (`Bulk-Majorana-DL.tex:305`) prints the intermediate string product over
  $l \in (n, m)$ (`Finset.Ioo i j`), which vanishes identically
  (`inner_majoranaStringCorrelator_open_eq_zero`, `inner_majoranaStringCorrelator_open_ne_sq`);
  including the left endpoint $l \in [n, m)$ (`Finset.Ico i j`) gives the constant value
  $\bar{a}_1^2 = \sin^2(2\theta)$ (`inner_majoranaStringCorrelator_halfOpen_eq`).
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section PrivateHelpers

private noncomputable def siteAmp (s : Bool) (θ : ℝ) (b : Bool) : ℂ :=
  if b then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)

private lemma star_siteAmp (s : Bool) (θ : ℝ) (b : Bool) :
    starRingEnd ℂ (siteAmp s θ b) = siteAmp s θ b := by
  cases s <;> cases b <;>
    simp only [siteAmp, Bool.false_eq_true, ↓reduceIte, Complex.conj_ofReal, map_mul, map_one,
      map_neg]

private lemma siteAmp_pair_overlap (s1 s2 : Bool) (θ : ℝ) :
    starRingEnd ℂ (siteAmp s1 θ false) * siteAmp s2 θ false +
      starRingEnd ℂ (siteAmp s1 θ true) * siteAmp s2 θ true =
      if s1 = s2 then 1 else (Real.cos (2 * θ) : ℂ) := by
  rw [star_siteAmp, star_siteAmp]
  have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  cases s1 <;> cases s2 <;>
    simp only [siteAmp, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, one_mul, neg_one_mul]
  · rw [← h1]; ring
  · rw [hcos]; ring
  · rw [hcos]; ring
  · rw [← h1]; ring

private lemma siteAmp_pair_X (s1 s2 : Bool) (θ : ℝ) :
    starRingEnd ℂ (siteAmp s1 θ false) * siteAmp s2 θ true +
      starRingEnd ℂ (siteAmp s1 θ true) * siteAmp s2 θ false =
      if s1 = s2 then (if s1 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) else 0 := by
  rw [star_siteAmp, star_siteAmp]
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  cases s1 <;> cases s2 <;>
    simp only [siteAmp, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, one_mul, neg_one_mul]
  · rw [hsin]; ring
  · ring
  · ring
  · rw [hsin]; ring

private lemma siteAmp_pair_Y (s1 s2 : Bool) (θ : ℝ) :
    starRingEnd ℂ (siteAmp s1 θ false) * (-Complex.I * (bitSpin false : ℂ) * siteAmp s2 θ true) +
      starRingEnd ℂ (siteAmp s1 θ true) * (-Complex.I * (bitSpin true : ℂ) * siteAmp s2 θ false) =
      if s1 = s2 then 0
      else -Complex.I * (if s2 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  rw [star_siteAmp, star_siteAmp]
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  cases s1 <;> cases s2 <;>
    simp only [siteAmp, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, bitSpin_false,
      bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  · ring
  · rw [hsin]; ring
  · rw [hsin]; ring
  · ring

private noncomputable def factorKet {N : ℕ} (f : Fin N → Bool → ℂ) : QubitSpace N :=
  WithLp.toLp 2 (fun x : Fin N → Bool ↦ ∏ j : Fin N, f j (x j))

private lemma disorderLineSpinState_eq_factorKet {N : ℕ} (s : Bool) (θ : ℝ) :
    disorderLineSpinState N s θ = factorKet (fun _ b ↦ siteAmp s θ b) := by
  ext x; simp [disorderLineSpinState_apply, factorKet, siteAmp]

private lemma inner_factorKet {N : ℕ} (f g : Fin N → Bool → ℂ) :
    ⟪factorKet f, factorKet g⟫_ℂ = ∏ j : Fin N,
      (starRingEnd ℂ (f j false) * g j false + starRingEnd ℂ (f j true) * g j true) := by
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun x _ ↦ by
    simp only [factorKet, RCLike.inner_apply, map_prod]
    rw [mul_comm, ← Finset.prod_mul_distrib]]
  simpa [Fintype.sum_bool, add_comm] using
    (Fintype.prod_sum (fun j b ↦ starRingEnd ℂ (f j b) * g j b)).symm

private lemma pauliXOp_factorKet {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliXOp i (factorKet f) = factorKet (Function.update f i (fun b ↦ f i (!b))) := by
  ext x; simp only [pauliXOp_apply, factorKet, bitFlip_eval]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i <;> simp [hji]

private lemma pauliYOp_factorKet {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliYOp i (factorKet f) =
      factorKet (Function.update f i (fun b ↦ -Complex.I * (bitSpin b : ℂ) * f i (!b))) := by
  ext x; simp only [pauliYOp_apply, factorKet]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
      (fun j ↦ Function.update f i (fun b ↦ -Complex.I * (bitSpin b : ℂ) * f i (!b)) j (x j))
      (Finset.mem_univ i),
    Function.update_self, bitFlip_same, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    have hji := (Finset.mem_erase.mp hj).1
    rw [bitFlip_ne x hji, Function.update_of_ne hji]

private lemma pauliZOp_factorKet {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliZOp i (factorKet f) =
      factorKet (Function.update f i (fun b ↦ (bitSpin b : ℂ) * f i b)) := by
  ext x; simp only [pauliZOp_apply, factorKet]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
      (fun j ↦ Function.update f i (fun b ↦ (bitSpin b : ℂ) * f i b) j (x j))
      (Finset.mem_univ i),
    Function.update_self, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma noncommProd_Ico_eq_pauliZ {N : ℕ} (s : Finset (Fin N)) :
    s.noncommProd (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
      (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _) =
      s.noncommProd pauliZOp (pairwise_commute_pauliZOp _) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, ih]

private lemma noncommProd_pauliZOp_factorKet {N : ℕ} (S : Finset (Fin N))
    (f : Fin N → Bool → ℂ) :
    (S.noncommProd pauliZOp (pairwise_commute_pauliZOp _)) (factorKet f) =
      factorKet (fun j b ↦ if j ∈ S then (bitSpin b : ℂ) * f j b else f j b) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih, pauliZOp_factorKet]
    congr 1; funext j b
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma jordanWignerStringOp_siteAmp_factorKet {N : ℕ} (k : ℕ) (f : Fin N → Bool) (θ : ℝ)
    (m : Fin N → Bool → ℂ) (hm : ∀ j : Fin N, j.1 < k → m j = fun b ↦ siteAmp (f j) θ b) :
    jordanWignerStringOp k (factorKet m) =
      factorKet (fun j b ↦ if j.1 < k then siteAmp (!f j) θ b else m j b) := by
  rw [jordanWignerStringOp_def, noncommProd_pauliZOp_factorKet]
  congr 1; funext j b
  by_cases hjk : j.1 < k
  · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩), ite_eq_left hjk, hm j hjk]
    cases f j <;> cases b <;> simp [siteAmp]
  · simp [hjk]

private lemma majoranaAOp_factorKet {N : ℕ} (f : Fin N → Bool) (θ : ℝ) (i : Fin N) :
    majoranaAOp i (factorKet (fun j b ↦ siteAmp (f j) θ b)) =
      ((-1 : ℂ) ^ i.1) •
        factorKet (fun j b ↦
          if j = i then siteAmp (f i) θ (!b)
          else siteAmp (if j.1 < i.1 then !f j else f j) θ b) := by
  rw [majoranaAOp_apply, pauliXOp_factorKet,
    jordanWignerStringOp_siteAmp_factorKet i.1 f θ _ fun j hj ↦ by
      simp [ne_of_lt (show j < i from hj)]]
  congr 2; funext j b
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hlt : j.1 < i.1 <;> simp [hji, hlt]

private lemma majoranaBOp_factorKet {N : ℕ} (f : Fin N → Bool) (θ : ℝ) (i : Fin N) :
    majoranaBOp i (factorKet (fun j b ↦ siteAmp (f j) θ b)) =
      ((-1 : ℂ) ^ i.1) •
        factorKet (fun j b ↦
          if j = i then -Complex.I * (bitSpin b : ℂ) * siteAmp (f i) θ (!b)
          else siteAmp (if j.1 < i.1 then !f j else f j) θ b) := by
  rw [majoranaBOp_apply, pauliYOp_factorKet,
    jordanWignerStringOp_siteAmp_factorKet i.1 f θ _ fun j hj ↦ by
      simp [ne_of_lt (show j < i from hj)]]
  congr 2; funext j b
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hlt : j.1 < i.1 <;> simp [hji, hlt]

private lemma card_filter_lt_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)).card = i.1 := by
  have him : (Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)).image Fin.val =
      Finset.range i.1 := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨by rintro ⟨j, hji, rfl⟩; exact hji, fun hm ↦ ⟨⟨m, lt_trans hm i.2⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

private lemma prod_one_site_eval {N : ℕ} (s1 : Bool) (f : Fin N → Bool) (θ : ℝ) (i : Fin N)
    (gi : Bool → ℂ) (ci : ℂ)
    (hg : starRingEnd ℂ (siteAmp s1 θ false) * gi false +
        starRingEnd ℂ (siteAmp s1 θ true) * gi true = ci) :
    ⟪factorKet (fun _ b ↦ siteAmp s1 θ b),
      factorKet (fun j b ↦ if j = i then gi b else siteAmp (f j) θ b)⟫_ℂ =
      ci * (∏ j ∈ (Finset.univ : Finset (Fin N)).erase i,
        if s1 = f j then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) := by
  rw [inner_factorKet, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i)]
  simp only [↓reduceIte, hg]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp only [ite_eq_right hji]
  exact siteAmp_pair_overlap s1 (f j) θ

private lemma prod_erase_eq_pow_of_lt {N : ℕ} (s1 s2 : Bool) (θ : ℝ) (i : Fin N) :
    (∏ j ∈ (Finset.univ : Finset (Fin N)).erase i,
      if s1 = (if j.1 < i.1 then !s2 else s2) then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) =
      (if s1 = !s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ i.1 *
        (if s1 = s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ (N - 1 - i.1) := by
  let S := (Finset.univ : Finset (Fin N)).erase i
  have hcongr : (∏ j ∈ S, if s1 = (if j.1 < i.1 then !s2 else s2)
        then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) =
      ∏ j ∈ S, if j.1 < i.1 then (if s1 = !s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ))
        else (if s1 = s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by by_cases h : j.1 < i.1 <;> simp [h]
  have hL : (S.filter (fun j : Fin N ↦ j.1 < i.1)) =
      Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) := by
    ext j; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h ↦ h.2, fun hj ↦ ⟨fun e ↦ by subst e; exact Nat.lt_irrefl _ hj, hj⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun j : Fin N ↦ j.1 < i.1)
  have hS : S.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hL, card_filter_lt_fin, hS] at hsum
  have hiN : i.1 < N := i.2
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hL, card_filter_lt_fin]
  congr 2; omega

private lemma prod_two_site_eval {N : ℕ} (s1 : Bool) (f : Fin N → Bool) (θ : ℝ)
    {i j : Fin N} (hij : i ≠ j) (gi gj : Bool → ℂ) (ci cj : ℂ)
    (hi : starRingEnd ℂ (siteAmp s1 θ false) * gi false +
        starRingEnd ℂ (siteAmp s1 θ true) * gi true = ci)
    (hj : starRingEnd ℂ (siteAmp s1 θ false) * gj false +
        starRingEnd ℂ (siteAmp s1 θ true) * gj true = cj) :
    ⟪factorKet (fun _ b ↦ siteAmp s1 θ b),
      factorKet (fun k b ↦
        if k = i then gi b else if k = j then gj b else siteAmp (f k) θ b)⟫_ℂ =
      ci * cj * (∏ k ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j,
        if s1 = f k then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) := by
  rw [inner_factorKet,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [↓reduceIte, ite_eq_right hij.symm, hi, hj, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  simp only [ite_eq_right hki, ite_eq_right hkj]
  exact siteAmp_pair_overlap s1 (f k) θ

private lemma prod_double_erase_eq_pow_of_lt {N : ℕ} (s1 s2 : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    (∏ l ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j,
      if s1 = (if l.1 < i.1 then !(if l.1 < j.1 then !s2 else s2)
        else (if l.1 < j.1 then !s2 else s2))
      then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) =
      (if s1 = !s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ (j.1 - i.1 - 1) *
        (if s1 = s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ (N - 1 - j.1 + i.1) := by
  let S := ((Finset.univ : Finset (Fin N)).erase i).erase j
  let p : Fin N → Prop := fun l ↦ i.1 < l.1 ∧ l.1 < j.1
  have hij_nat : i.1 < j.1 := hij
  have hjN : j.1 < N := j.2
  have hcongr : (∏ l ∈ S, if s1 = (if l.1 < i.1 then !(if l.1 < j.1 then !s2 else s2)
          else (if l.1 < j.1 then !s2 else s2))
        then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) =
      ∏ l ∈ S, if p l then (if s1 = !s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ))
        else (if s1 = s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hlj : l.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hl).1
    have hli : l.1 ≠ i.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    by_cases h1 : l.1 < i.1 <;> by_cases h2 : l.1 < j.1 <;>
      simp only [h1, h2, ↓reduceIte, Bool.not_not]
    · simp only [p, ite_eq_right (by omega : ¬(i.1 < l.1 ∧ l.1 < j.1))]
    · exact False.elim (by omega)
    · simp only [p, ite_eq_left (⟨by omega, h2⟩ : i.1 < l.1 ∧ l.1 < j.1)]
    · simp only [p, ite_eq_right (by omega : ¬(i.1 < l.1 ∧ l.1 < j.1))]
  have hA : S.filter p = Finset.Ioo i j := by
    ext l; simp only [S, p, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_Ioo, Fin.lt_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ne_of_lt h.2, ne_of_gt h.1⟩, h⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := S) p
  have hS : S.card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hA, Fin.card_Ioo, hS] at hsum
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hA, Fin.card_Ioo]
  congr 2; omega

private lemma neg_one_pow_add_one_eq_sub {i j : ℕ} (hij : i < j) :
    ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ j) * (-1 : ℂ) = (-1 : ℂ) ^ (j - i - 1) := by
  have hpow : i + j + 1 = (j - i - 1) + 2 * (i + 1) := by omega
  calc ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ j) * (-1 : ℂ)
      = (-1 : ℂ) ^ (i + j + 1) := by rw [← pow_add, pow_succ]
    _ = (-1 : ℂ) ^ ((j - i - 1) + 2 * (i + 1)) := by rw [hpow]
    _ = (-1 : ℂ) ^ (j - i - 1) := by rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma two_point_majorana_inner_of_lt {N : ℕ} (s1 s2 : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i < j) (isBi isBj : Bool) :
    ⟪disorderLineSpinState N s1 θ,
      ((if isBi then majoranaBOp i else majoranaAOp i) ∘ₗ
        (if isBj then majoranaBOp j else majoranaAOp j))
        (disorderLineSpinState N s2 θ)⟫_ℂ =
      ((-1 : ℂ) ^ j.1) * ((-1 : ℂ) ^ i.1) *
        (if isBi then
          (if s1 = !s2 then 0
           else -Complex.I * (if !s2 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
         else
          (if s1 = !s2 then (if s1 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) else 0)) *
        (if isBj then
          (if s1 = s2 then 0
           else -Complex.I * (if s2 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
         else
          (if s1 = s2 then (if s1 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) else 0)) *
        (if s1 = !s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ (j.1 - i.1 - 1) *
        (if s1 = s2 then (1 : ℂ) else (Real.cos (2 * θ) : ℂ)) ^ (N - 1 - j.1 + i.1) := by
  have hne : i ≠ j := ne_of_lt hij
  have hij_lt : i.1 < j.1 := hij
  let gi : Bool → ℂ := fun b ↦
    if isBi then -Complex.I * (bitSpin b : ℂ) * siteAmp (!s2) θ (!b)
    else siteAmp (!s2) θ (!b)
  let gj : Bool → ℂ := fun b ↦
    if isBj then -Complex.I * (bitSpin b : ℂ) * siteAmp s2 θ (!b) else siteAmp s2 θ (!b)
  have hopj : (if isBj then majoranaBOp j else majoranaAOp j)
        (factorKet (fun _ b ↦ siteAmp s2 θ b)) =
      ((-1 : ℂ) ^ j.1) • factorKet (fun k b ↦
        if k = j then gj b else siteAmp (if k.1 < j.1 then !s2 else s2) θ b) := by
    cases isBj <;> [exact majoranaAOp_factorKet _ θ j; exact majoranaBOp_factorKet _ θ j]
  have hopi : ∀ ψ : QubitSpace N,
      (if isBi then majoranaBOp i else majoranaAOp i) ψ =
        ((-1 : ℂ) ^ i.1) • jordanWignerStringOp i.1
          ((if isBi then pauliYOp i else pauliXOp i) ψ) := fun ψ ↦ by
    cases isBi <;> [exact majoranaAOp_apply i ψ; exact majoranaBOp_apply i ψ]
  have hpauli :
      (if isBi then pauliYOp i else pauliXOp i)
        (factorKet (fun k b ↦
          if k = j then gj b else siteAmp (if k.1 < j.1 then !s2 else s2) θ b)) =
        factorKet (fun k b ↦
          if k = i then gi b
          else if k = j then gj b
          else siteAmp (if k.1 < j.1 then !s2 else s2) θ b) := by
    cases isBi
    · simp only [Bool.false_eq_true, ↓reduceIte, pauliXOp_factorKet]
      congr 1; funext k b
      by_cases hki : k = i
      · subst hki; simp [gi, hne, hij_lt]
      · simp [hki]
    · simp only [↓reduceIte, pauliYOp_factorKet]
      congr 1; funext k b
      by_cases hki : k = i
      · subst hki; simp [gi, hne, hij_lt]
      · simp [hki]
  rw [LinearMap.comp_apply, disorderLineSpinState_eq_factorKet, disorderLineSpinState_eq_factorKet,
    hopj, LinearMap.map_smul, hopi, hpauli,
    jordanWignerStringOp_siteAmp_factorKet i.1 (fun k ↦ if k.1 < j.1 then !s2 else s2) θ _
      fun k hk ↦ by
        have hki : k ≠ i := ne_of_lt (show k < i from hk)
        have hkj : k ≠ j := ne_of_lt (lt_trans (show k < i from hk) hij)
        funext b; simp [hki, hkj],
    inner_smul_right, inner_smul_right]
  have hfn : (fun k b ↦ if k.1 < i.1 then siteAmp (!(if k.1 < j.1 then !s2 else s2)) θ b
      else if k = i then gi b else if k = j then gj b
      else siteAmp (if k.1 < j.1 then !s2 else s2) θ b) =
      (fun k b ↦ if k = i then gi b else if k = j then gj b
        else siteAmp (if k.1 < i.1 then !(if k.1 < j.1 then !s2 else s2)
          else (if k.1 < j.1 then !s2 else s2)) θ b) := by
    funext k b
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hne.symm, Nat.not_lt_of_gt hij_lt]
      · by_cases hlt : k.1 < i.1 <;> simp [hki, hkj, hlt]
  rw [hfn, prod_two_site_eval s1 _ θ hne gi gj _ _ rfl rfl,
    prod_double_erase_eq_pow_of_lt s1 s2 θ hij]
  have hgi : starRingEnd ℂ (siteAmp s1 θ false) * gi false +
      starRingEnd ℂ (siteAmp s1 θ true) * gi true =
      if isBi then
        (if s1 = !s2 then 0
         else -Complex.I * (if !s2 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
      else
        (if s1 = !s2 then (if s1 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) else 0) := by
    cases isBi
    · simpa [gi] using siteAmp_pair_X s1 (!s2) θ
    · simpa [gi] using siteAmp_pair_Y s1 (!s2) θ
  have hgj : starRingEnd ℂ (siteAmp s1 θ false) * gj false +
      starRingEnd ℂ (siteAmp s1 θ true) * gj true =
      if isBj then
        (if s1 = s2 then 0
         else -Complex.I * (if s2 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
      else
        (if s1 = s2 then (if s1 then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) else 0) := by
    cases isBj
    · simpa [gj] using siteAmp_pair_X s1 s2 θ
    · simpa [gj] using siteAmp_pair_Y s1 s2 θ
  rw [hgi, hgj]; ring

end PrivateHelpers

section OnePointMajorana

/-- Coordinate representation of the $a$-Majorana fermion edge wave function
$\bar{a}_n = \pm (-1)^n \sin(2\theta) \cos^n(2\theta)$ (`\eqref{Aav}`, $0$-based $n$). -/
noncomputable def majoranaAExpect (s : Bool) (θ : ℝ) (n : ℕ) : ℝ :=
  (if s then 1 else -1) * ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ n)

/-- Definitional expansion of `majoranaAExpect`. -/
lemma majoranaAExpect_def (s : Bool) (θ : ℝ) (n : ℕ) :
    majoranaAExpect s θ n =
      (if s then 1 else -1) * ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ n) := by
  dsimp only [majoranaAExpect]

/-- Evaluation lemma for `majoranaAExpect`. -/
@[simp, grind =]
lemma majoranaAExpect_apply (s : Bool) (θ : ℝ) (n : ℕ) :
    majoranaAExpect s θ n =
      (if s then 1 else -1) * ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ n) := by
  dsimp only [majoranaAExpect]

/-- **1-Point $a$-Majorana Expectation Value (`\eqref{Aav}`)**: for any site
$i \in \mathrm{Fin}\,N$,
$$\langle \Psi^\pm(\theta) | a_i | \Psi^\pm(\theta) \rangle = \bar{a}_i.$$ -/
theorem inner_majoranaAOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, majoranaAOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (majoranaAExpect s θ i.1 : ℂ) := by
  rw [disorderLineSpinState_eq_factorKet, majoranaAOp_factorKet, inner_smul_right,
    prod_one_site_eval s (fun j ↦ if j.1 < i.1 then !s else s) θ i _
      ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
      (by simpa using siteAmp_pair_X s s θ),
    prod_erase_eq_pow_of_lt s s θ i]
  have hne : (s = !s) = False := by cases s <;> decide
  simp only [hne, ↓reduceIte, one_pow, mul_one, majoranaAExpect_apply]
  cases s <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one] <;>
    ring

/-- **Left-Edge $a$-Majorana Specialization (`\eqref{a1}`)**: at $i = 0$,
$\langle \Psi^\pm | a_0 | \Psi^\pm \rangle = \langle \Psi^\pm | X_0 | \Psi^\pm \rangle =
\pm\sin(2\theta)$. -/
theorem inner_majoranaAOp_zero_eq_pauliXOp {N : ℕ} (hN : 0 < N) (s : Bool) (θ : ℝ) :
    ⟪disorderLineSpinState N s θ, majoranaAOp ⟨0, hN⟩ (disorderLineSpinState N s θ)⟫_ℂ =
      ⟪disorderLineSpinState N s θ, pauliXOp ⟨0, hN⟩ (disorderLineSpinState N s θ)⟫_ℂ ∧
      ⟪disorderLineSpinState N s θ, pauliXOp ⟨0, hN⟩ (disorderLineSpinState N s θ)⟫_ℂ =
        (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  refine ⟨?_, inner_pauliXOp_disorderLineSpinState s θ ⟨0, hN⟩⟩
  rw [inner_majoranaAOp_zero_disorderLineSpinState hN s θ,
    inner_pauliXOp_disorderLineSpinState s θ ⟨0, hN⟩]

/-- **Exponential Attenuation of the $a$-Majorana Edge Wave Function (`\eqref{a1}`)**: when
$\cos(2\theta) > 0$, $\bar{a}_n = (-1)^n \bar{a}_0 \exp(-n/\xi(\theta))$. -/
theorem majoranaAExpect_eq_exp (s : Bool) {θ : ℝ} (hθ : 0 < Real.cos (2 * θ)) (n : ℕ) :
    majoranaAExpect s θ n =
      ((-1 : ℝ) ^ n) * majoranaAExpect s θ 0 * Real.exp (-(n : ℝ) * invCorrelationLength θ) := by
  have hexp : Real.exp (-(n : ℝ) * invCorrelationLength θ) = Real.cos (2 * θ) ^ n := by
    rw [invCorrelationLength_apply, neg_mul_neg, Real.exp_nat_mul, Real.exp_log hθ]
  rw [hexp, majoranaAExpect_apply, majoranaAExpect_apply]
  simp only [pow_zero, mul_one]; ring

/-- **Infinite-Chain Normalization of the $a$-Majorana Edge Wave Function (`\eqref{a1}`)**:
whenever $|\cos(2\theta)| < 1$, $\sum_{n=0}^\infty \bar{a}_n^2 = 1$. -/
theorem hasSum_sq_majoranaAExpect (s : Bool) {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) :
    HasSum (fun n : ℕ ↦ majoranaAExpect s θ n ^ 2) 1 := by
  have hr0 : 0 ≤ Real.cos (2 * θ) ^ 2 := sq_nonneg _
  have hr1 : Real.cos (2 * θ) ^ 2 < 1 := by nlinarith [abs_lt.mp hθ]
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.sin (2 * θ) ^ 2)
  have hnorm : Real.sin (2 * θ) ^ 2 * (1 - Real.cos (2 * θ) ^ 2)⁻¹ = 1 := by
    have hne : 1 - Real.cos (2 * θ) ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
    rw [eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * θ)), mul_inv_cancel₀ hne]
  rw [hnorm] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [majoranaAExpect_apply]
  have hs : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
  have hpow : (((-1 : ℝ) ^ n) ^ 2) = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hs, hpow, one_mul, one_mul, ← pow_mul, mul_comm n 2, pow_mul]

/-- **Non-Local String Order Parameter (`\eqref{SOPDL}`)**: for every site $i \in \mathrm{Fin}\,N$,
$$(-1)^i \left\langle \Psi^\pm(\theta) \left| \Bigl(\prod_{l < i} i b_l a_l\Bigr) a_i \right|
\Psi^\pm(\theta) \right\rangle = \bar{a}_0.$$ -/
theorem inner_stringOrderMajoranaAOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ((-1 : ℂ) ^ i.1) *
        ⟪disorderLineSpinState N s θ,
          ((Finset.univ.filter (fun l : Fin N ↦ l.1 < i.1)).noncommProd
            (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
            (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _))
            (majoranaAOp i (disorderLineSpinState N s θ))⟫_ℂ =
      (majoranaAExpect s θ 0 : ℂ) := by
  have hjw : jordanWignerStringOp i.1 ∘ₗ majoranaAOp i = ((-1 : ℂ) ^ i.1) • pauliXOp i := by
    rw [majoranaAOp_def, LinearMap.comp_smul, ← LinearMap.comp_assoc,
      jordanWignerStringOp_comp_self, LinearMap.id_comp]
  rw [noncommProd_Ico_eq_pauliZ, ← jordanWignerStringOp_def, ← LinearMap.comp_apply, hjw,
    LinearMap.smul_apply, inner_smul_right, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul, inner_pauliXOp_disorderLineSpinState, majoranaAExpect_apply]
  simp only [pow_zero, mul_one]
  cases s <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, one_mul, neg_one_mul]

/-- **1-Point $b$-Majorana Expectation Value (`\eqref{Bav}`)**: for all $N, s, \theta, i$,
$\langle \Psi^\pm(\theta) | b_i | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaBOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, majoranaBOp i (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [disorderLineSpinState_eq_factorKet, majoranaBOp_factorKet, inner_smul_right,
    prod_one_site_eval s (fun j ↦ if j.1 < i.1 then !s else s) θ i _ 0
      (by simpa using siteAmp_pair_Y s s θ),
    zero_mul, mul_zero]

/-- **Local Parity Bilinear Expectation (`\eqref{ABnav}`)**: for all $N, s, \theta, i$,
$\langle \Psi^\pm(\theta) | i b_i a_i | \Psi^\pm(\theta) \rangle = \cos(2\theta)$. -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    (i : Fin N) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i)) (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) := by
  rw [← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, inner_pauliZOp_disorderLineSpinState]

/-- **1-Point $a$-Majorana Cross-Overlap (`\eqref{Aover}`)**: for all $N, s, \theta, i$,
$\langle \Psi^\mp(\theta) | a_i | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaAOp_disorderLineSpinState_neg_pos {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N (!s) θ, majoranaAOp i (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [disorderLineSpinState_eq_factorKet, disorderLineSpinState_eq_factorKet, majoranaAOp_factorKet,
    inner_smul_right, prod_one_site_eval (!s) (fun j ↦ if j.1 < i.1 then !s else s) θ i _ 0
      (by have h := siteAmp_pair_X (!s) s θ
          have hne : ((!s) = s) = False := by cases s <;> decide
          simpa [hne] using h),
    zero_mul, mul_zero]

/-- Coordinate representation of the $b$-Majorana tunneling overlap wave function
$i\tilde{b}_n = (-1)^n \sin(2\theta)\cos^{N-1-n}(2\theta)$ (`\eqref{Bover}`, $0$-based $n$). -/
noncomputable def majoranaBOverlap (N : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ (N - 1 - n))

/-- Definitional expansion of `majoranaBOverlap`. -/
lemma majoranaBOverlap_def (N : ℕ) (θ : ℝ) (n : ℕ) :
    majoranaBOverlap N θ n =
      ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ (N - 1 - n)) := by
  dsimp only [majoranaBOverlap]

/-- Evaluation lemma for `majoranaBOverlap`. -/
@[simp, grind =]
lemma majoranaBOverlap_apply (N : ℕ) (θ : ℝ) (n : ℕ) :
    majoranaBOverlap N θ n =
      ((-1 : ℝ) ^ n) * Real.sin (2 * θ) * (Real.cos (2 * θ) ^ (N - 1 - n)) := by
  dsimp only [majoranaBOverlap]

/-- **1-Point $b$-Majorana Tunneling Overlap (`\eqref{Bover}`)**: for every site
$i \in \mathrm{Fin}\,N$,
$$\langle \Psi^-(\theta) | i b_i | \Psi^+(\theta) \rangle = i\tilde{b}_i.$$ -/
theorem inner_I_smul_majoranaBOp_disorderLineSpinState_neg_pos {N : ℕ} (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N false θ,
      (Complex.I • majoranaBOp i) (disorderLineSpinState N true θ)⟫_ℂ =
      (majoranaBOverlap N θ i.1 : ℂ) := by
  rw [LinearMap.smul_apply, inner_smul_right, disorderLineSpinState_eq_factorKet,
    disorderLineSpinState_eq_factorKet, majoranaBOp_factorKet, inner_smul_right,
    prod_one_site_eval false (fun j ↦ if j.1 < i.1 then !true else true) θ i _
      (-Complex.I * (Real.sin (2 * θ) : ℂ)) (by simpa using siteAmp_pair_Y false true θ),
    prod_erase_eq_pow_of_lt false true θ i]
  have h1 : (false = true) = False := by decide
  simp only [Bool.not_true, ↓reduceIte, one_pow, one_mul, h1, majoranaBOverlap_apply]
  have hII : Complex.I * (((-1 : ℂ) ^ i.1) * (-Complex.I * (Real.sin (2 * θ) : ℂ) *
      (Real.cos (2 * θ) : ℂ) ^ (N - 1 - i.1))) =
      ((-1 : ℂ) ^ i.1) * (Real.sin (2 * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) ^ (N - 1 - i.1) := by
    calc Complex.I * (((-1 : ℂ) ^ i.1) * (-Complex.I * (Real.sin (2 * θ) : ℂ) *
          (Real.cos (2 * θ) : ℂ) ^ (N - 1 - i.1)))
        = -(Complex.I * Complex.I) * (((-1 : ℂ) ^ i.1) * (Real.sin (2 * θ) : ℂ) *
          (Real.cos (2 * θ) : ℂ) ^ (N - 1 - i.1)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hII]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- **Right-Edge $b$-Majorana Tunneling Specialization (`\eqref{bN}`)**: at the right endpoint
$i = \mathrm{Fin.last}\,M$ of a chain of length $M + 1$,
$\langle \Psi^- | i b_M | \Psi^+ \rangle = (-1)^M \sin(2\theta)$. -/
theorem inner_I_smul_majoranaBOp_last_disorderLineSpinState (M : ℕ) (θ : ℝ) :
    ⟪disorderLineSpinState (M + 1) false θ,
      (Complex.I • majoranaBOp (Fin.last M)) (disorderLineSpinState (M + 1) true θ)⟫_ℂ =
      ((-1 : ℂ) ^ M) * (Real.sin (2 * θ) : ℂ) := by
  rw [inner_I_smul_majoranaBOp_disorderLineSpinState_neg_pos, majoranaBOverlap_apply, Fin.val_last]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- **Edge-Mirror Symmetry (`\eqref{bN}`)**: $|\tilde{b}_i| = |\bar{a}_{N-1-i}|$ for every site
$i \in \mathrm{Fin}\,N$ and $s \in \mathrm{Bool}$. -/
theorem abs_majoranaBOverlap_eq_abs_majoranaAExpect {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    |majoranaBOverlap N θ i.1| = |majoranaAExpect s θ (N - 1 - i.1)| := by
  rw [majoranaBOverlap_apply, majoranaAExpect_apply]
  have hs : |if s then (1 : ℝ) else -1| = 1 := by cases s <;> norm_num
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one, hs]

end OnePointMajorana

section TwoPointMajorana

/-- **2-Point $b$-$a$ Majorana Green's Function (`\eqref{MajGFmnB}`)**: for $i < j$,
$$\langle \Psi^\pm(\theta) | i b_i a_j | \Psi^\pm(\theta) \rangle =
(-1)^{j - i - 1} \sin^2(2\theta) \cos^{j - i - 1}(2\theta).$$ -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_of_lt {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) (disorderLineSpinState N s θ)⟫_ℂ =
      ((-1 : ℂ) ^ (j.1 - i.1 - 1)) * (Real.sin (2 * θ) : ℂ) ^ 2 *
        (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1) := by
  have h := two_point_majorana_inner_of_lt s s θ hij true false
  have hne : (s = !s) = False := by cases s <;> decide
  simp only [↓reduceIte, Bool.false_eq_true, hne, one_pow, mul_one] at h
  have hs_mul : (if !s then (1 : ℂ) else -1) * (if s then (1 : ℂ) else -1) = -1 := by
    cases s <;> norm_num
  rw [LinearMap.smul_apply, inner_smul_right, h]
  calc Complex.I * (((-1 : ℂ) ^ j.1) * ((-1 : ℂ) ^ i.1) *
        (-Complex.I * (if !s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) *
        ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) *
        (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1))
      = -(Complex.I * Complex.I) * (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1) *
          ((if !s then (1 : ℂ) else -1) * (if s then (1 : ℂ) else -1))) *
          (Real.sin (2 * θ) : ℂ) ^ 2 * (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1) := by ring
    _ = ((-1 : ℂ) ^ (j.1 - i.1 - 1)) * (Real.sin (2 * θ) : ℂ) ^ 2 *
          (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1) := by
        rw [Complex.I_mul_I, hs_mul, neg_neg, one_mul, neg_one_pow_add_one_eq_sub hij]

/-- **2-Point $a$-$b$ Majorana Green's Function (`\eqref{MajGFmnL}`)**: for $i < j$,
$\langle \Psi^\pm(\theta) | i a_i b_j | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  have h := two_point_majorana_inner_of_lt s s θ hij false true
  have hne : (s = !s) = False := by cases s <;> decide
  simp only [Bool.false_eq_true, ↓reduceIte, hne, mul_zero, zero_mul] at h
  rw [LinearMap.smul_apply, inner_smul_right, h, mul_zero]

/-- **2-Point $b$-$a$ Majorana Tunneling Overlap (`\eqref{ABoverB}`)**: for $i < j$,
$\langle \Psi^-(\theta) | i b_i a_j | \Psi^+(\theta) \rangle = 0$. -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_neg_pos_of_lt {N : ℕ} (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    ⟪disorderLineSpinState N false θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) (disorderLineSpinState N true θ)⟫_ℂ = 0 := by
  have h := two_point_majorana_inner_of_lt false true θ hij true false
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, zero_mul] at h
  rw [LinearMap.smul_apply, inner_smul_right, h, mul_zero]

/-- **2-Point $a$-$b$ Majorana Tunneling Overlap (`\eqref{ABoverL}`)**: for $i < j$,
$$\langle \Psi^-(\theta) | i a_i b_j | \Psi^+(\theta) \rangle =
(-1)^{j - i - 1} \sin^2(2\theta) \cos^{N - j + i - 1}(2\theta).$$ -/
theorem inner_I_smul_majoranaAOp_comp_majoranaBOp_neg_pos_of_lt {N : ℕ} (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    ⟪disorderLineSpinState N false θ,
      (Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) (disorderLineSpinState N true θ)⟫_ℂ =
      ((-1 : ℂ) ^ (j.1 - i.1 - 1)) * (Real.sin (2 * θ) : ℂ) ^ 2 *
        (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1) := by
  have hj_lt : j.1 < N := j.2
  have hexp : N - 1 - j.1 + i.1 = N - j.1 + i.1 - 1 := by omega
  have h := two_point_majorana_inner_of_lt false true θ hij false true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, one_pow, mul_one, hexp] at h
  rw [LinearMap.smul_apply, inner_smul_right, h]
  calc Complex.I * (((-1 : ℂ) ^ j.1) * ((-1 : ℂ) ^ i.1) *
        (-1 * (Real.sin (2 * θ) : ℂ)) * (-Complex.I * (Real.sin (2 * θ) : ℂ)) *
        (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1))
      = -(Complex.I * Complex.I) * (((-1 : ℂ) ^ i.1) * ((-1 : ℂ) ^ j.1) * (-1 : ℂ)) *
          (Real.sin (2 * θ) : ℂ) ^ 2 * (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1) := by ring
    _ = ((-1 : ℂ) ^ (j.1 - i.1 - 1)) * (Real.sin (2 * θ) : ℂ) ^ 2 *
          (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1) := by
        rw [Complex.I_mul_I, neg_neg, one_mul, neg_one_pow_add_one_eq_sub hij]

/-- **Opposite-End Majorana Overlap (`\eqref{EdgeOver}`)**: on a chain of length $N = M + 2$,
$$\langle \Psi^-(\theta) | i a_0 b_{M+1} | \Psi^+(\theta) \rangle =
(-1)^{M+2} \sin^2(2\theta).$$ -/
theorem inner_I_smul_majoranaAOp_zero_majoranaBOp_last_neg_pos (M : ℕ) (θ : ℝ) :
    ⟪disorderLineSpinState (M + 2) false θ,
      (Complex.I • (majoranaAOp (0 : Fin (M + 2)) ∘ₗ majoranaBOp (Fin.last (M + 1))))
        (disorderLineSpinState (M + 2) true θ)⟫_ℂ =
      ((-1 : ℂ) ^ (M + 2)) * (Real.sin (2 * θ) : ℂ) ^ 2 := by
  have hlt : (0 : Fin (M + 2)) < Fin.last (M + 1) := Fin.last_pos
  rw [inner_I_smul_majoranaAOp_comp_majoranaBOp_neg_pos_of_lt θ hlt, Fin.val_zero, Fin.val_last]
  have h1 : M + 2 - (M + 1) + 0 - 1 = 0 := by omega
  have h2 : M + 1 - 0 - 1 = M := by omega
  have h3 : (-1 : ℂ) ^ M = (-1 : ℂ) ^ (M + 2) := by rw [pow_add, neg_one_sq, mul_one]
  rw [h1, h2, h3, pow_zero, mul_one]

private lemma inner_majoranaAOp_comp_majoranaAOp_of_lt {N : ℕ} (s1 s2 : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i < j) :
    ⟪disorderLineSpinState N s1 θ,
      (majoranaAOp i ∘ₗ majoranaAOp j) (disorderLineSpinState N s2 θ)⟫_ℂ = 0 := by
  have h := two_point_majorana_inner_of_lt s1 s2 θ hij false false
  cases s1 <;> cases s2 <;> simpa using h

private lemma inner_majoranaBOp_comp_majoranaBOp_of_lt {N : ℕ} (s1 s2 : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i < j) :
    ⟪disorderLineSpinState N s1 θ,
      (majoranaBOp i ∘ₗ majoranaBOp j) (disorderLineSpinState N s2 θ)⟫_ℂ = 0 := by
  have h := two_point_majorana_inner_of_lt s1 s2 θ hij true true
  cases s1 <;> cases s2 <;> simpa using h

/-- **Vanishing of Pure-$a$ Two-Point Averages (`\eqref{AABB}`)**: for $i \neq j$,
$\langle \Psi^\pm(\theta) | a_i a_j | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaAOp_comp_majoranaAOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    ⟪disorderLineSpinState N s θ,
      (majoranaAOp i ∘ₗ majoranaAOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact inner_majoranaAOp_comp_majoranaAOp_of_lt s s θ hlt
  · rw [majoranaAOp_comp_majoranaAOp_of_ne hij, LinearMap.neg_apply, inner_neg_right,
      inner_majoranaAOp_comp_majoranaAOp_of_lt s s θ hgt, neg_zero]

/-- **Vanishing of Pure-$b$ Two-Point Averages (`\eqref{AABB}`)**: for $i \neq j$,
$\langle \Psi^\pm(\theta) | b_i b_j | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaBOp_comp_majoranaBOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    ⟪disorderLineSpinState N s θ,
      (majoranaBOp i ∘ₗ majoranaBOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact inner_majoranaBOp_comp_majoranaBOp_of_lt s s θ hlt
  · rw [majoranaBOp_comp_majoranaBOp_of_ne hij, LinearMap.neg_apply, inner_neg_right,
      inner_majoranaBOp_comp_majoranaBOp_of_lt s s θ hgt, neg_zero]

/-- **Vanishing of Pure-$a$ Two-Point Cross-Overlaps (`\eqref{AABBover}`)**: for $i \neq j$,
$\langle \Psi^\mp(\theta) | a_i a_j | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaAOp_comp_majoranaAOp_neg_pos_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    ⟪disorderLineSpinState N (!s) θ,
      (majoranaAOp i ∘ₗ majoranaAOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact inner_majoranaAOp_comp_majoranaAOp_of_lt (!s) s θ hlt
  · rw [majoranaAOp_comp_majoranaAOp_of_ne hij, LinearMap.neg_apply, inner_neg_right,
      inner_majoranaAOp_comp_majoranaAOp_of_lt (!s) s θ hgt, neg_zero]

/-- **Vanishing of Pure-$b$ Two-Point Cross-Overlaps (`\eqref{AABBover}`)**: for $i \neq j$,
$\langle \Psi^\mp(\theta) | b_i b_j | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaBOp_comp_majoranaBOp_neg_pos_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    ⟪disorderLineSpinState N (!s) θ,
      (majoranaBOp i ∘ₗ majoranaBOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact inner_majoranaBOp_comp_majoranaBOp_of_lt (!s) s θ hlt
  · rw [majoranaBOp_comp_majoranaBOp_of_ne hij, LinearMap.neg_apply, inner_neg_right,
      inner_majoranaBOp_comp_majoranaBOp_of_lt (!s) s θ hgt, neg_zero]

end TwoPointMajorana

section StringAndFourPointCorrelators

private def HasOrthogonalSite {N : ℕ} (s : Bool) (θ : ℝ) (p : Fin N) (ψ : QubitSpace N) : Prop :=
  ∀ x : Fin N → Bool,
    starRingEnd ℂ (siteAmp s θ false) * ψ.ofLp (Function.update x p false) +
      starRingEnd ℂ (siteAmp s θ true) * ψ.ofLp (Function.update x p true) = 0

private lemma inner_eq_zero_of_hasOrthogonalSite {N : ℕ} (s : Bool) (θ : ℝ) (p : Fin N)
    {ψ : QubitSpace N} (hψ : HasOrthogonalSite s θ p ψ) :
    ⟪disorderLineSpinState N s θ, ψ⟫_ℂ = 0 := by
  let e : Bool × ({j : Fin N // j ≠ p} → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ⟨b, y⟩ j ↦ if h : j = p then b else y ⟨j, h⟩
      invFun := fun x ↦ ⟨x p, fun j ↦ x j.1⟩
      left_inv := fun ⟨b, y⟩ ↦ by ext1 <;> [simp; (funext j; simp [j.2])]
      right_inv := fun x ↦ by funext j; by_cases hj : j = p <;> simp [hj] }
  rw [PiLp.inner_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun (y : {j : Fin N // j ≠ p} → Bool) _ ↦ ?_
  rw [Fintype.sum_bool]
  have heq : ∀ b : Bool, e (b, y) = Function.update (e (false, y)) p b := fun b ↦ by
    funext j; by_cases hj : j = p <;> simp [e, hj]
  have hprod : ∀ b : Bool,
      (disorderLineSpinState N s θ).ofLp (e (b, y)) =
        siteAmp s θ b * ∏ j : {j : Fin N // j ≠ p}, siteAmp s θ (y j) := fun b ↦ by
    rw [disorderLineSpinState_apply,
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ p)]
    have hp : (if e (b, y) p then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ)
        else (Real.cos θ : ℂ)) = siteAmp s θ b := by simp [e, siteAmp]
    rw [hp]; congr 1
    let eSub : {j : Fin N // j ≠ p} ≃ {j : Fin N // j ∈ (Finset.univ : Finset (Fin N)).erase p} :=
      Equiv.subtypeEquivRight fun j ↦ by simp
    rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin N)).erase p),
      ← Equiv.prod_comp eSub.symm]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [e, siteAmp, (Finset.mem_erase.mp j.2).1]; rfl
  simp only [RCLike.inner_apply, hprod, map_mul, star_siteAmp]
  have hre : ψ.ofLp (e (true, y)) * (siteAmp s θ true *
        starRingEnd ℂ (∏ j : {j : Fin N // j ≠ p}, siteAmp s θ (y j))) +
      ψ.ofLp (e (false, y)) * (siteAmp s θ false *
        starRingEnd ℂ (∏ j : {j : Fin N // j ≠ p}, siteAmp s θ (y j))) =
      starRingEnd ℂ (∏ j : {j : Fin N // j ≠ p}, siteAmp s θ (y j)) *
        (starRingEnd ℂ (siteAmp s θ false) * ψ.ofLp (Function.update (e (false, y)) p false) +
          starRingEnd ℂ (siteAmp s θ true) *
            ψ.ofLp (Function.update (e (false, y)) p true)) := by
    rw [← heq false, ← heq true, star_siteAmp, star_siteAmp]; ring
  rw [hre, hψ (e (false, y)), mul_zero]

private lemma hasOrthogonalSite_factorKet {N : ℕ} (s : Bool) (θ : ℝ) (p : Fin N)
    (m : Fin N → Bool → ℂ)
    (hm : starRingEnd ℂ (siteAmp s θ false) * m p false +
      starRingEnd ℂ (siteAmp s θ true) * m p true = 0) :
    HasOrthogonalSite s θ p (factorKet m) := fun x ↦ by
  have hterm : ∀ b : Bool, (factorKet m).ofLp (Function.update x p b) =
      m p b * ∏ j ∈ (Finset.univ : Finset (Fin N)).erase p, m j (x j) := fun b ↦ by
    simp only [factorKet]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ p),
      Function.update_self]
    exact congrArg (m p b * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [hterm false, hterm true]
  linear_combination (∏ j ∈ (Finset.univ : Finset (Fin N)).erase p, m j (x j)) * hm

private lemma hasOrthogonalSite_smul {N : ℕ} (s : Bool) (θ : ℝ) (p : Fin N) (c : ℂ)
    {ψ : QubitSpace N} (hψ : HasOrthogonalSite s θ p ψ) :
    HasOrthogonalSite s θ p (c • ψ) := fun x ↦ by
  simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination c * hψ x

private lemma bitFlip_update_comm {N : ℕ} {p q : Fin N} (hqp : q ≠ p) (x : Fin N → Bool)
    (b : Bool) : bitFlip q (Function.update x p b) = Function.update (bitFlip q x) p b := by
  funext j; by_cases hjp : j = p
  · subst hjp; rw [bitFlip_ne _ hqp.symm, Function.update_self, Function.update_self]
  · by_cases hjq : j = q
    · subst hjq; simp [bitFlip_same, Function.update_of_ne hjp]
    · simp [bitFlip_ne _ hjq, Function.update_of_ne hjp]

private lemma hasOrthogonalSite_pauliXOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {p q : Fin N}
    (hqp : q ≠ p) {ψ : QubitSpace N} (hψ : HasOrthogonalSite s θ p ψ) :
    HasOrthogonalSite s θ p (pauliXOp q ψ) := fun x ↦ by
  simp only [pauliXOp_apply, bitFlip_update_comm hqp x false, bitFlip_update_comm hqp x true]
  exact hψ (bitFlip q x)

private lemma hasOrthogonalSite_pauliYOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {p q : Fin N}
    (hqp : q ≠ p) {ψ : QubitSpace N} (hψ : HasOrthogonalSite s θ p ψ) :
    HasOrthogonalSite s θ p (pauliYOp q ψ) := fun x ↦ by
  simp only [pauliYOp_apply, bitFlip_update_comm hqp x false, bitFlip_update_comm hqp x true,
    Function.update_of_ne hqp]
  linear_combination (-Complex.I * (bitSpin (x q) : ℂ)) * hψ (bitFlip q x)

private lemma hasOrthogonalSite_jordanWignerStringOp_of_le {N : ℕ} (s : Bool) (θ : ℝ) {p : Fin N}
    {k : ℕ} (hkp : k ≤ p.1) {ψ : QubitSpace N} (hψ : HasOrthogonalSite s θ p ψ) :
    HasOrthogonalSite s θ p (jordanWignerStringOp k ψ) := fun x ↦ by
  simp only [jordanWignerStringOp_apply]
  have hprod : ∀ b : Bool,
      (∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < k),
        (bitSpin (Function.update x p b l) : ℂ)) =
        ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < k), (bitSpin (x l) : ℂ) := fun b ↦
    Finset.prod_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne
        (fun e ↦ by subst e; exact Nat.not_lt_of_ge hkp (Finset.mem_filter.mp hl).2)]
  rw [hprod false, hprod true]
  linear_combination (∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < k),
    (bitSpin (x l) : ℂ)) * hψ x

private lemma list_prod_majoranaOp_hasOrthogonalSite {N : ℕ} (isB : Bool) (s : Bool) (θ : ℝ)
    (p : Fin N) (L : List (Fin N)) (hL : ∀ q ∈ L, q < p) {ψ : QubitSpace N}
    (hψ : HasOrthogonalSite s θ p ψ) :
    HasOrthogonalSite s θ p
      ((L.map (fun q ↦ if isB then majoranaBOp q else majoranaAOp q)).prod ψ) := by
  induction L with
  | nil => simpa using hψ
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hqp := hL q List.mem_cons_self
    have hqs := ih fun r hr ↦ hL r (List.mem_cons_of_mem q hr)
    cases isB
    · rw [ite_eq_right Bool.false_ne_true, majoranaAOp_apply]
      exact hasOrthogonalSite_smul s θ p _ (hasOrthogonalSite_jordanWignerStringOp_of_le s θ
        (le_of_lt hqp) (hasOrthogonalSite_pauliXOp_of_ne s θ (ne_of_lt hqp) hqs))
    · rw [ite_eq_left rfl, majoranaBOp_apply]
      exact hasOrthogonalSite_smul s θ p _ (hasOrthogonalSite_jordanWignerStringOp_of_le s θ
        (le_of_lt hqp) (hasOrthogonalSite_pauliYOp_of_ne s θ (ne_of_lt hqp) hqs))

/-- **Erratum 1 Disproof (`\eqref{StrCFunDL}`)**: for $i + 1 < j$, the open string product over
$l \in (i, j)$ (`Finset.Ioo i j`) vanishes identically on $|\Psi^\pm(\theta)\rangle$,
disproving the printed index range in `Bulk-Majorana-DL.tex:305` whenever $\sin(2\theta) \neq 0$. -/
theorem inner_majoranaStringCorrelator_open_eq_zero {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i.1 + 1 < j.1) :
    ((-1 : ℂ) ^ (i.1 + j.1)) *
        ⟪disorderLineSpinState N s θ,
          (majoranaAOp i ∘ₗ
            ((Finset.Ioo i j).noncommProd
              (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
              (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _)) ∘ₗ
            majoranaAOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  have hij_lt : i < j := Nat.lt_of_succ_lt hij
  have hij_nat : i.1 < j.1 := hij_lt
  have hne : i ≠ j := ne_of_lt hij_lt
  have hni_Ioo : i ∉ Finset.Ioo i j := by simp
  have hns : (s = !s) = False := by cases s <;> decide
  refine mul_eq_zero_of_right _ (inner_eq_zero_of_hasOrthogonalSite s θ i ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, majoranaAOp_apply]
  refine hasOrthogonalSite_smul s θ i _
    (hasOrthogonalSite_jordanWignerStringOp_of_le s θ le_rfl ?_)
  rw [disorderLineSpinState_eq_factorKet, majoranaAOp_factorKet, LinearMap.map_smul,
    noncommProd_Ico_eq_pauliZ, LinearMap.map_smul, noncommProd_pauliZOp_factorKet,
    pauliXOp_factorKet]
  refine hasOrthogonalSite_smul s θ i _ (hasOrthogonalSite_factorKet s θ i _ ?_)
  simp only [Function.update_self, hni_Ioo, ↓reduceIte, hne, hij_nat]
  simpa [hns] using siteAmp_pair_X s (!s) θ

/-- **Erratum 1 Refutation (`\eqref{StrCFunDL}`)**: whenever $\sin(2\theta) \neq 0$ and
$i + 1 < j$, the open-interval string correlator over $l \in (i, j)$ fails to equal
$\bar{a}_0^2 = \sin^2(2\theta)$, refuting `Bulk-Majorana-DL.tex:305`. -/
theorem inner_majoranaStringCorrelator_open_ne_sq {N : ℕ} (s : Bool) {θ : ℝ}
    (hθ : Real.sin (2 * θ) ≠ 0) {i j : Fin N} (hij : i.1 + 1 < j.1) :
    ((-1 : ℂ) ^ (i.1 + j.1)) *
        ⟪disorderLineSpinState N s θ,
          (majoranaAOp i ∘ₗ
            ((Finset.Ioo i j).noncommProd
              (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
              (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _)) ∘ₗ
            majoranaAOp j) (disorderLineSpinState N s θ)⟫_ℂ ≠
      (majoranaAExpect s θ 0 : ℂ) ^ 2 := by
  rw [inner_majoranaStringCorrelator_open_eq_zero s θ hij, majoranaAExpect_apply]
  simp only [pow_zero, mul_one]
  have hs : (if s then (1 : ℝ) else -1) ≠ 0 := by cases s <;> norm_num
  have hneR : ((if s then (1 : ℝ) else -1) * Real.sin (2 * θ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hs hθ)
  exact Ne.symm (by exact_mod_cast hneR)

/-- **Repaired Constant Bulk String Correlator (`\eqref{StrCFunDL}`)**: for $i < j$, including the
left endpoint in $l \in [i, j)$ (`Finset.Ico i j`) yields the exact non-attenuating value
$\sin^2(2\theta) = \bar{a}_0^2$, independent of separation $j - i$. -/
theorem inner_majoranaStringCorrelator_halfOpen_eq {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i < j) :
    ((-1 : ℂ) ^ (i.1 + j.1)) *
        ⟪disorderLineSpinState N s θ,
          (majoranaAOp i ∘ₗ
            ((Finset.Ico i j).noncommProd
              (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
              (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _)) ∘ₗ
            majoranaAOp j) (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.sin (2 * θ) : ℂ) ^ 2 := by
  have hfac := congr_arg (((-1 : ℂ) ^ (i.1 + j.1)) • ·) (pauliXOp_comp_pauliXOp_of_lt hij)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hfac
  have hcongr := DFunLike.congr_fun hfac.symm (disorderLineSpinState N s θ)
  rw [LinearMap.smul_apply] at hcongr
  rw [← inner_pauliXOp_comp_pauliXOp_disorderLineSpinState s θ (ne_of_lt hij),
    LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (majoranaAOp i),
    ← LinearMap.comp_apply _ (majoranaAOp j), LinearMap.comp_assoc, hcongr, inner_smul_right,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Nearest-neighbor Majorana bilinear expectation
$\langle \Psi^\pm(\theta) | i b_i a_{i+1} | \Psi^\pm(\theta) \rangle = \sin^2(2\theta)$
(`{\eqref{OscDL}}`). -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_succ {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N)
    (hi : i.1 + 1 < N) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp ⟨i.1 + 1, hi⟩))
        (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.sin (2 * θ) : ℂ) ^ 2 := by
  rw [inner_I_smul_majoranaBOp_comp_majoranaAOp_of_lt s θ (Nat.lt_succ_self i.1)]
  simp

/-- The 4-point bulk Majorana correlation function
$\mathfrak{G}_{ij} = \langle \Psi^\pm(\theta) | (i b_i a_{i+1})(i b_j a_{j+1}) |
\Psi^\pm(\theta) \rangle$ (`\eqref{4MCorr}`). -/
noncomputable def fourPointMajoranaCorrelator {N : ℕ} (s : Bool) (θ : ℝ) (i j : Fin N)
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) : ℂ :=
  ⟪disorderLineSpinState N s θ,
    ((Complex.I • (majoranaBOp i ∘ₗ majoranaAOp ⟨i.1 + 1, hi⟩)) ∘ₗ
      (Complex.I • (majoranaBOp j ∘ₗ majoranaAOp ⟨j.1 + 1, hj⟩)))
      (disorderLineSpinState N s θ)⟫_ℂ

/-- Definitional expansion of `fourPointMajoranaCorrelator`. -/
lemma fourPointMajoranaCorrelator_def {N : ℕ} (s : Bool) (θ : ℝ) (i j : Fin N)
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) :
    fourPointMajoranaCorrelator s θ i j hi hj =
      ⟪disorderLineSpinState N s θ,
        ((Complex.I • (majoranaBOp i ∘ₗ majoranaAOp ⟨i.1 + 1, hi⟩)) ∘ₗ
          (Complex.I • (majoranaBOp j ∘ₗ majoranaAOp ⟨j.1 + 1, hj⟩)))
          (disorderLineSpinState N s θ)⟫_ℂ := by
  dsimp only [fourPointMajoranaCorrelator]

/-- Evaluation lemma for `fourPointMajoranaCorrelator`. -/
@[simp, grind =]
lemma fourPointMajoranaCorrelator_apply {N : ℕ} (s : Bool) (θ : ℝ) (i j : Fin N)
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) :
    fourPointMajoranaCorrelator s θ i j hi hj =
      ⟪disorderLineSpinState N s θ,
        ((Complex.I • (majoranaBOp i ∘ₗ majoranaAOp ⟨i.1 + 1, hi⟩)) ∘ₗ
          (Complex.I • (majoranaBOp j ∘ₗ majoranaAOp ⟨j.1 + 1, hj⟩)))
          (disorderLineSpinState N s θ)⟫_ℂ := by
  dsimp only [fourPointMajoranaCorrelator]

private lemma pauliXOp_factorKet_ite {N : ℕ} (S : Finset (Fin N)) (f : Bool → ℂ)
    {i : Fin N} (hi : i ∉ S) :
    pauliXOp i (factorKet (fun k b ↦ if k ∈ S then f (!b) else f b)) =
      factorKet (fun k b ↦ if k ∈ insert i S then f (!b) else f b) := by
  rw [pauliXOp_factorKet]; congr 1; funext k b
  by_cases hki : k = i
  · subst hki; simp [hi]
  · simp [hki]

/-- **4-Point Bulk Majorana Correlator (`\eqref{4MCorr}`)**: for any separated dimers $i + 1 < j$,
$$\mathfrak{G}_{ij} = \langle \Psi^\pm | i b_i a_{i+1} | \Psi^\pm \rangle
\langle \Psi^\pm | i b_j a_{j+1} | \Psi^\pm \rangle = \sin^4(2\theta),$$
constant throughout the bulk and independent of $j - i$. -/
theorem fourPointMajoranaCorrelator_eq {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) (hij : i.1 + 1 < j.1) :
    fourPointMajoranaCorrelator s θ i j hi hj =
      ⟪disorderLineSpinState N s θ,
        (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp ⟨i.1 + 1, hi⟩))
          (disorderLineSpinState N s θ)⟫_ℂ *
        ⟪disorderLineSpinState N s θ,
          (Complex.I • (majoranaBOp j ∘ₗ majoranaAOp ⟨j.1 + 1, hj⟩))
            (disorderLineSpinState N s θ)⟫_ℂ ∧
      fourPointMajoranaCorrelator s θ i j hi hj = (Real.sin (2 * θ) : ℂ) ^ 4 := by
  let i1 : Fin N := ⟨i.1 + 1, hi⟩
  let j1 : Fin N := ⟨j.1 + 1, hj⟩
  have h1 : j ∉ ({j1} : Finset (Fin N)) := by simp [j1, Fin.ext_iff]
  have h2 : i1 ∉ ({j, j1} : Finset (Fin N)) := by simp [i1, j1, Fin.ext_iff]; omega
  have h3 : i ∉ ({i1, j, j1} : Finset (Fin N)) := by simp [i1, j1, Fin.ext_iff]; omega
  let S : Finset (Fin N) := insert i (insert i1 (insert j {j1}))
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hfour : fourPointMajoranaCorrelator s θ i j hi hj = (Real.sin (2 * θ) : ℂ) ^ 4 := by
    rw [fourPointMajoranaCorrelator_apply,
      ← pauliXOp_comp_pauliXOp_of_succ (i := i) (j := i1) rfl,
      ← pauliXOp_comp_pauliXOp_of_succ (i := j) (j := j1) rfl,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      disorderLineSpinState_eq_factorKet,
      show factorKet (fun _ b ↦ siteAmp s θ b) =
        factorKet (fun k b ↦ if k ∈ (∅ : Finset (Fin N)) then siteAmp s θ (!b)
          else siteAmp s θ b) by simp,
      pauliXOp_factorKet_ite ∅ (siteAmp s θ) (Finset.notMem_empty j1),
      show insert j1 (∅ : Finset (Fin N)) = {j1} from rfl,
      pauliXOp_factorKet_ite {j1} (siteAmp s θ) h1,
      pauliXOp_factorKet_ite {j, j1} (siteAmp s θ) h2,
      pauliXOp_factorKet_ite {i1, j, j1} (siteAmp s θ) h3,
      inner_factorKet]
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hprod :
        (∏ k : Fin N, (starRingEnd ℂ (siteAmp s θ false) *
            (if k ∈ S then siteAmp s θ (!false) else siteAmp s θ false) +
          starRingEnd ℂ (siteAmp s θ true) *
            (if k ∈ S then siteAmp s θ (!true) else siteAmp s θ true))) =
          ∏ k : Fin N, if k ∈ S then ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
            else 1 :=
      Finset.prod_congr rfl fun k _ ↦ by
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceIte, Bool.not_false, Bool.not_true]
          simpa using siteAmp_pair_X s s θ
        · simp only [hk, ↓reduceIte]
          simpa using siteAmp_pair_overlap s s θ
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  refine ⟨?_, hfour⟩
  rw [hfour, inner_I_smul_majoranaBOp_comp_majoranaAOp_succ s θ i hi,
    inner_I_smul_majoranaBOp_comp_majoranaAOp_succ s θ j hj]
  ring

/-- **Vanishing of Pure-$a$ Multi-Point Correlators (Concluding Remarks)**: for any strictly
increasing sequence $f_0 < f_1 < \cdots < f_{k+1}$ of $k + 2$ sites ($k \ge 0$),
$\langle \Psi^\pm(\theta) | a_{f_0} a_{f_1} \cdots a_{f_{k+1}} | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_prod_majoranaAOp_disorderLineSpinState {N k : ℕ} (s : Bool) (θ : ℝ)
    {f : Fin (k + 2) → Fin N} (hf : StrictMono f) :
    ⟪disorderLineSpinState N s θ,
      ((List.ofFn (fun r ↦ majoranaAOp (f r))).prod) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  let p : Fin N := f ⟨k, by omega⟩
  let q : Fin N := f ⟨k + 1, by omega⟩
  have hpq : p < q := hf (show (⟨k, by omega⟩ : Fin (k + 2)) < ⟨k + 1, by omega⟩ from
    Nat.lt_succ_self k)
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hpq_lt : p.1 < q.1 := hpq
  let L : List (Fin N) := List.ofFn (fun r : Fin k ↦ f ⟨r.1, by omega⟩)
  have hsplit : List.ofFn (fun r : Fin (k + 2) ↦ majoranaAOp (f r)) =
      L.map majoranaAOp ++ [majoranaAOp p, majoranaAOp q] := by
    have hof : List.ofFn f = L ++ [p, q] := by
      have hdrop : List.ofFn (fun r : Fin (k + 1) ↦ f ⟨r.1, by omega⟩) = L ++ [p] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [List.ofFn_succ', show (fun i : Fin (k + 1) ↦ f i.castSucc) =
        fun r : Fin (k + 1) ↦ f ⟨r.1, by omega⟩ from rfl, hdrop, List.concat_eq_append,
        List.append_assoc]; rfl
    rw [show List.ofFn (fun r : Fin (k + 2) ↦ majoranaAOp (f r)) =
        (List.ofFn f).map majoranaAOp by rw [List.map_ofFn]; rfl, hof, List.map_append]; rfl
  rw [hsplit, List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
    mul_apply_eq_comp, mul_apply_eq_comp]
  refine inner_eq_zero_of_hasOrthogonalSite s θ p ?_
  refine list_prod_majoranaOp_hasOrthogonalSite false s θ p L (fun r hr ↦ ?_) ?_
  · rw [List.mem_ofFn] at hr; rcases hr with ⟨idx, rfl⟩
    exact hf (show (⟨idx.1, by omega⟩ : Fin (k + 2)) < ⟨k, by omega⟩ from idx.2)
  · rw [disorderLineSpinState_eq_factorKet, majoranaAOp_factorKet, LinearMap.map_smul,
      majoranaAOp_apply, pauliXOp_factorKet,
      jordanWignerStringOp_siteAmp_factorKet p.1 (fun l ↦ if l.1 < q.1 then !s else s) θ _
        fun l hl ↦ by
          have hlp : l ≠ p := ne_of_lt (show l < p from hl)
          have hlq : l ≠ q := ne_of_lt (lt_trans (show l < p from hl) hpq)
          funext b; simp [hlp, hlq]]
    refine hasOrthogonalSite_smul s θ p _ (hasOrthogonalSite_smul s θ p _
      (hasOrthogonalSite_factorKet s θ p _ ?_))
    have hns : (s = !s) = False := by cases s <;> decide
    simpa [Nat.lt_irrefl, Function.update_self, hpq_ne, hpq_lt, hns] using
      siteAmp_pair_X s (!s) θ

/-- **Vanishing of Pure-$b$ Multi-Point Correlators (Concluding Remarks)**: for any strictly
increasing sequence $f_0 < f_1 < \cdots < f_{k+1}$ of $k + 2$ sites ($k \ge 0$),
$\langle \Psi^\pm(\theta) | b_{f_0} b_{f_1} \cdots b_{f_{k+1}} | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_prod_majoranaBOp_disorderLineSpinState {N k : ℕ} (s : Bool) (θ : ℝ)
    {f : Fin (k + 2) → Fin N} (hf : StrictMono f) :
    ⟪disorderLineSpinState N s θ,
      ((List.ofFn (fun r ↦ majoranaBOp (f r))).prod) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  let p : Fin N := f ⟨k + 1, by omega⟩
  let L : List (Fin N) := List.ofFn (fun r : Fin (k + 1) ↦ f r.castSucc)
  have hsplit : List.ofFn (fun r : Fin (k + 2) ↦ majoranaBOp (f r)) =
      L.map majoranaBOp ++ [majoranaBOp p] := by
    have hof : List.ofFn f = L ++ [p] := by rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [show List.ofFn (fun r : Fin (k + 2) ↦ majoranaBOp (f r)) =
        (List.ofFn f).map majoranaBOp by rw [List.map_ofFn]; rfl, hof, List.map_append]; rfl
  rw [hsplit, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_apply_eq_comp]
  refine inner_eq_zero_of_hasOrthogonalSite s θ p ?_
  refine list_prod_majoranaOp_hasOrthogonalSite true s θ p L (fun r hr ↦ ?_) ?_
  · rw [List.mem_ofFn] at hr; rcases hr with ⟨idx, rfl⟩
    exact hf (show idx.castSucc < ⟨k + 1, by omega⟩ from idx.2)
  · rw [disorderLineSpinState_eq_factorKet, majoranaBOp_factorKet]
    refine hasOrthogonalSite_smul s θ p _ (hasOrthogonalSite_factorKet s θ p _ ?_)
    simpa using siteAmp_pair_Y s s θ

end StringAndFourPointCorrelators

end Papers.arxiv_2607_29615
